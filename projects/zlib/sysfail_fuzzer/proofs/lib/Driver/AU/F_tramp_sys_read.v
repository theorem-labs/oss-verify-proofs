(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU TrampSysStmt3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import WriteKitA ReadKitA ReadGoA ReadCaseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteCaseP ReadGoP ReadCaseP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section RtR.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Local Notation read_rest_A := (ReadKitA.read_rest_A RNG).
Local Notation read_rest_badA := (ReadCaseA.read_rest_badA RNG RIMG).
Local Notation read_rest_efault_nA := (ReadCaseA.read_rest_efault_nA RNG RIMG).
Local Notation read_rest_einvalA := (ReadCaseA.read_rest_einvalA RNG RIMG).
Local Notation read_rest_goA := (ReadCaseA.read_rest_goA RNG RIMG).

 
Lemma read_restA : read_rest_A (fun _ _ _ _ _ => True).
Proof.
  unfold ReadKitA.read_rest_A. intros until junk. intros _ SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR.
  assert (DW : ropen s fd \/ ~ ropen s fd).
  { unfold ropen. destruct (Z_le_dec 3 fd); [| right; lia].
    destruct (Z_lt_dec fd 67); [| right; lia].
    destruct (Z.eq_dec (d_used (fd_slot s (fd - 3))) 0); [right; lia |].
    destruct (Z.eq_dec (d_acc (fd_slot s (fd - 3))) 1); [right; lia | left; lia]. }
  destruct DW as [WO | WN].
  2: exact (read_rest_badA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo junk WN SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR).
  destruct (Z_lt_le_dec SSIZE_MAX n) as [N1 | N1].
  1: { assert (N1' : n > SSIZE_MAX) by lia.
       exact (read_rest_efault_nA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo junk (conj WO N1') SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3 SEP4 TP CTX BAS RTAC RSTK RERR). }
  destruct (rw_overflows (d_off (fd_slot s (fd - 3))) n) eqn:OV.
  1: exact (read_rest_einvalA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m s errv buf fd n en lo junk (conj WO (conj N1 OV)) SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3
              SEP4 TP CTX BAS RTAC RSTK RERR).
  exact (read_rest_goA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m s errv buf fd n en lo junk (conj WO (conj N1 OV)) SC ERR ST LO FR A0 FD A3 EN A2 NR BUF MI SEP1 SEP2 SEP3
           SEP4 TP CTX BAS RTAC RSTK RERR).
Qed.

 
Lemma read_rest_eqA : forall (s : sysS) (errv buf : word) (fd n en lo r e' : Z) (bs : list Z) (s' : sysS) (junk : list byte),
  read_body s (bv_unsigned errv) fd n (bv_unsigned buf =? 0) en = (r, e', bs, s') ->
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat (read_dst_len n)) junk]) ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + read_dst_len n <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  WriteKitA.wk_ctx RNG 48 m sp tp lo ->
  (bv_unsigned buf <> 0%Z -> buf_asanA m RNG (bv_unsigned buf) (read_dst_len n)) ->
  (bv_unsigned buf <> 0%Z -> buf_rt_apartA (bv_unsigned buf) (read_dst_len n)) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) (read_dst_len n) junk m r e' bs s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 (Z_to_bv 64 AddrAUS.d_fabsent)
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x6c))) fc None m (seg_rom psegsAUS)).
Proof.
  intros s errv buf fd n en lo r e' bs s' junk MODEL.
  intros ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m.
  pose proof (read_restA ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s errv buf fd n en lo junk I) as R.
  rewrite MODEL in R. exact R.
Qed.

End RtR.

Section RtA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma tramp_sys_readSAU_walk : TrampSysStmt3SAU.tramp_sys_readSAU_stmt3.
Proof.
  unfold TrampSysStmt3SAU.tramp_sys_readSAU_stmt3.
  intros until lo. intros SC ERR ST LO -> FD -> NR DST MI SEP1 SEP2 SEP3 SEP4 TP ICP EAM BAS RTAC RIMG RSTK RERR.
  unfold READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP1, SEP2, SEP4, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEP4.
  whide SEP4.
  rewrite sys_read_body.
  pose proof (conj SC I) as SCK.
  pose proof SC as SC0.
  destruct SC as (C0 & C1 & C2 & C3 & C4 & WF).
  pose proof WF as WF0. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  destruct (list6 _ LL) as (l0 & l1 & l2 & l3 & l4 & l5 & EL).
  destruct (list6 _ LP) as (p0 & p1 & p2 & p3 & p4 & p5 & EP).
  destruct (list6 _ LC) as (c0 & c1 & c2 & c3 & c4 & c5 & EC).
  assert (Rl0 : 0 <= l0 <= PLAN_MAX) by (rewrite EL in RL; apply (proj1 (Forall_forall _ _) RL); left; reflexivity).
  assert (Rp0 : 0 <= p0 < 2 ^ 32) by (rewrite EP in RP; apply (proj1 (Forall_forall _ _) RP); left; reflexivity).
  assert (Rc0 : 0 <= c0 < 2 ^ 32) by (rewrite EC in RC; apply (proj1 (Forall_forall _ _) RC); left; reflexivity).
  unfold PLAN_MAX in Rl0.
  pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned a1, bv_unsigned a1 + read_dst_len n); (errno_addr tp, errno_addr tp + 4);
                          stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
   
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (addr! (AddrAUS.d_fabsent + 40), addr! (AddrAUS.d_fabsent + 88))]%Z m) as MUt.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF0 H0)) in SC0.
  destruct SC0 as (_ & _ & CL & CP & CC & _ & _ & _ & CT & _ & _ & _).
  pose proof (conj CT I) as CTK. clear CT.
  pose proof (conj ERR I) as ERRK. clear ERR.
  pose proof (conj DST I) as DSTK. clear DST.
  rewrite EL in CL. rewrite EP in CP. rewrite EC in CC. cbn [map] in CL, CP, CC.
  match type of CL with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 16)) in CL by reflexivity end.
  match type of CP with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 40)) in CP by reflexivity end.
  match type of CC with rw_cells _ _ ?A _ => replace A with (addr! (AddrAUS.d_fabsent + 64)) in CC by reflexivity end.
  clear C0 C1 C2 C3 C4.
  destruct (read_body (ticked s K_READ) (bv_unsigned errv) fd n (bv_unsigned a1 =? 0) (entry_of s K_READ))
    as [[[r e'] bs] s'] eqn:MODEL.
  carve_frame 48%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
   
  apply (rw_cells_C4_low psegsAUS _ _ []
           [C4 (Z_to_bv 64 p1); C4 (Z_to_bv 64 p2); C4 (Z_to_bv 64 p3); C4 (Z_to_bv 64 p4); C4 (Z_to_bv 64 p5)] _
           (m32 (p0 + 1)) (tick_low p0 Rp0)) in CP.
  apply (rw_cells_C4_low psegsAUS _ _ []
           [C4 (Z_to_bv 64 c1); C4 (Z_to_bv 64 c2); C4 (Z_to_bv 64 c3); C4 (Z_to_bv 64 c4); C4 (Z_to_bv 64 c5)] _
           (m32 (c0 + 1)) (tick_low c0 Rc0)) in CC.
  pose proof (sys_wf_ticked s K_READ ltac:(unfold K_READ; lia) WF0) as WFt.
  assert (ENE : entry_of s K_READ = if p0 <? l0 then nth (Z.to_nat p0) (nth 0 (s_tab s) []) 0 else -1).
  { rewrite entry_of_eq, EP, EL. reflexivity. }
  rewrite ENE in MODEL. clear ENE.
  rewrite ticked_eq, EP, EC in WFt, MODEL.
  change (nthz [p0; p1; p2; p3; p4; p5] K_READ) with p0 in WFt, MODEL.
  change (nthz [c0; c1; c2; c3; c4; c5] K_READ) with c0 in WFt, MODEL.
  change (setz [p0; p1; p2; p3; p4; p5] K_READ (m32 (p0 + 1))) with [m32 (p0 + 1); p1; p2; p3; p4; p5] in WFt, MODEL.
  change (setz [c0; c1; c2; c3; c4; c5] K_READ (m32 (c0 + 1))) with [m32 (c0 + 1); c1; c2; c3; c4; c5] in WFt, MODEL.
  match type of MUt with munch ?Wt m ?m1 =>
    pose proof (sys_cells_counts psegsAUS AddrAUS.d_fabsent _ m m1 s _ _ WFt (magree_of_munch psegsAUS Wt m m1 MUt WM)
                  ltac:(intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; lia)
                  (proj1 SCK) CP CC) as SC1
  end.
  match type of MUt with munch ?Wt m ?m1 =>
    pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 ERRK)) as ERR;
    assert (ERRR : forall a, errno_addr tp <= a < errno_addr tp + Z.of_nat (cells_size [C4 errv]) -> outside Wt a)
      by (intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; unfold SYS_END, PLAN_TAB in SEP3;
          repeat split; try exact I; lia);
    specialize (ERR ERRR); clear ERRR
  end.
  match type of MUt with munch ?Wt m ?m1 =>
    assert (DST1 : bv_unsigned a1 <> 0 -> rw_cells psegsAUS m1 (bv_unsigned a1) [CB (Z.to_nat (read_dst_len n)) junk]);
    [ let HB := fresh "HB" in let SA := fresh "SA" in let SB := fresh "SB" in
      intro HB; destruct (SEP4 HB) as (SA & SB & _); unfold SYS_END, PLAN_TAB in SA;
      refine (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 DSTK HB) _);
      let a := fresh "a" in let Ha := fresh "Ha" in
      intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; lia
    | ]
  end.
   
  lazymatch type of MUt with munch ?W0 ?m0 ?mc =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (48 + 4096))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MUt]);
    assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp - 48) 4096)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKD |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (48 + 4096)) (48 + 4096));
          [lia | lia | lia | lia | lia | exact SZKD]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT | exact MUt | exact WM |];
          intros x Hx; cbn [outside]; repeat split; try exact I; lia);
    pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
    destruct RTI1 as (RI1 & RI2 & RI3);
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUt WM) RI1) as RJ1;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUt WM) RI2) as RJ2;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUt WM) RI3) as RJ3;
    specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    assert (RTI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          exact (conj RJ1 (conj RJ2 RJ3)));
    assert (SAS1 : sys_asanA mc RNG)
      by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *; split; [| split; [| exact WSS]];
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MUt]
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ]);
    assert (CTX1 : WriteKitA.wk_ctx RNG 48 mc sp tp lo);
    [ split; [| split; [exact SZKD | split; [exact S47 | split; [| exact EAM]]]];
      [ refine (conj ST (conj IHI (conj _ (conj _ (conj _ (conj _ (conj SZK1 (conj RT1 (conj RTI2 _)))))))));
        [ lia | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia | lia | clear - S16; Z.div_mod_to_equations; lia
        | eapply rng_sub; [exact RSTK | lia | lia] ]
      | pose proof SAS1 as (SZS1 & AWS1 & WSS1); split; [| split; [exact AWS1 | split; [exact WSS1 |]]];
        [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [unfold PLAN_TAB, SYS_END; lia | unfold PLAN_TAB, SYS_END; lia | exact SZS1]
        | eapply rng_sub; [exact RIMG | unfold PLAN_TAB, SYS_END; lia | unfold PLAN_TAB, SYS_END; lia] ] ]
    | ];
    assert (BAS1 : bv_unsigned a1 <> 0 -> buf_asanA mc RNG (bv_unsigned a1) (read_dst_len n));
    [ let HB := fresh "HB" in let Z0 := fresh "Z0" in let NZ := fresh "NZ" in let WN := fresh "WN" in
      let SZB := fresh "SZB" in let AWB := fresh "AWB" in let WSB := fresh "WSB" in let RNB := fresh "RNB" in
      let ARB := fresh "ARB" in
      intro HB; destruct (Z.eq_dec (read_dst_len n) 0) as [Z0 | NZ]; [left; exact Z0 |];
      destruct (BAS HB) as [Z0 | (SZB & AWB & WSB & RNB)]; [exfalso; exact (NZ Z0) |];
      assert (WN : 0 <= read_dst_len n)
        by (clear - NR; unfold read_dst_len, zmin;
            repeat match goal with |- context [if ?c then _ else _] => destruct c end; unfold MAX_RW_COUNT; lia);
      pose proof (proj1 AWB) as ARB;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in ARB;
      right; split; [| split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWB | exact WM] | exact (conj WSB RNB)]];
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m0 mc);
      [ clear - ARB; lia | clear - ARB; lia | clear - WN NZ; lia | exact OUTW | exact SZB | exact MUt ]
    | ]
  end.
  lstep. if_cases K; zify_cond K.
  -  
    lstep.
    assert (KP : l0 <= p0).
    { apply Z.nlt_ge. intro KL. apply (proj2 (sx32_u32_lt p0 l0 Rp0 ltac:(lia))) in KL.
      exact (proj1 (Z.le_ngt _ _) K KL). }
    replace (p0 <? l0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia).
    eapply evtF_mono.
    + eapply (read_rest_eqA RNG RIMG _ errv a1 fd n (-1) lo r e' bs s' junk MODEL).
      all: first [exact SC1 | exact ERR | exact ST | exact LO | exact FR | reflexivity | exact FD | (left; reflexivity)
                 | exact NR | exact DST1 | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SEP4 | exact TP | exact CTX1 | exact BAS1 | exact RTAC | exact RSTK | exact RERR
                 | (clear - LO; lia)].
    + intros ms' HP. unfold tramp_sys_read_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER' & BF').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' (conj ER' BF')))).
  -  
    lstep. lstep. lstep. lstep. lstep.
    apply (proj1 (sx32_u32_lt p0 l0 Rp0 ltac:(lia))) in K.
    rewrite (sx32_u32_low p0 Rp0).
    match type of MUt with munch ?Wt m ?m1 =>
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS Wt m m1 MUt WM) (proj1 CTK)) as CT1;
      assert (CTR : forall a, PLAN_TAB AddrAUS.d_fabsent <= a <
                      PLAN_TAB AddrAUS.d_fabsent + Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]) -> outside Wt a)
        by (intros a Ha; cbn [cells_size csize] in Ha; unfold PLAN_TAB in Ha; unfold SYS_END, PLAN_TAB in SEP2;
            cbn [outside]; repeat split; try exact I; lia);
      specialize (CT1 CTR); clear CTR
    end.
    pose proof CT1 as CW. destruct CW as [[CW _] _]. cbn [cells_wf cell_wf] in CW. destruct CW as [CW _].
    assert (HP0 : (Z.to_nat p0 < 256)%nat) by lia.
    pose proof (rw_cells_split_CB psegsAUS _ (PLAN_TAB AddrAUS.d_fabsent) [] 1536 _ []
                  [(256 * 0 + Z.to_nat p0)%nat; 1%nat; (1535 - Z.to_nat p0)%nat] CT1 ltac:(cbn [sum_nat]; lia)) as CT3.
    clear CT1. cbn [app mk_CB_cells] in CT3.
    match type of CT3 with rw_cells _ ?mm ?A [?c1; ?c2; ?c3] =>
      apply (proj1 (rw_cells_app psegsAUS mm A [c1] [c2; c3])) in CT3; destruct CT3 as [_ CT3];
      apply (proj1 (rw_cells_app psegsAUS mm _ [c2] [c3])) in CT3; destruct CT3 as [TB _]
    end.
    rewrite (firstn1_skipn (map (Z_to_bv 8) (concat (s_tab s))) (256 * 0 + Z.to_nat p0)%nat (Z_to_bv 8 0)
               ltac:(rewrite CW; lia)) in TB.
    rewrite (map_nth (Z_to_bv 8) (concat (s_tab s)) 0) in TB.
    assert (FTL : Forall (fun t => length t = 256%nat) (s_tab s)).
    { eapply Forall_impl; [| exact FT]. intros t Ht. destruct Ht as [Ht _]. rewrite Ht. reflexivity. }
    rewrite (nth_concat_rows (s_tab s) 0 (Z.to_nat p0) FTL ltac:(rewrite LT; unfold NKINDS; lia) HP0) in TB.
    apply rw_cells_CB1_C1 in TB.
    match type of TB with rw_cells _ _ ?A _ =>
      replace A with (p0 + addr! (AddrAUS.d_fabsent - 1054208)) in TB
        by (cbn [cells_size csize]; unfold PLAN_TAB; lia)
    end.
     
    rewrite (Z.add_comm (addr! (AddrAUS.d_fabsent - 1054208)) p0).
    lstep. lstep. lstep.
    assert (XR : 0 <= nth (Z.to_nat p0) (nth 0 (s_tab s) []) 0 < 256).
    { assert (R0 : In (nth 0 (s_tab s) []) (s_tab s)) by (apply nth_In; rewrite LT; unfold NKINDS; lia).
      destruct (proj1 (Forall_forall _ _) FT _ R0) as [RL0 RB0].
      apply (proj1 (Forall_forall _ _) RB0). apply nth_In. rewrite RL0. unfold PLAN_MAX. lia. }
    replace (p0 <? l0) with true in MODEL by (symmetry; apply Z.ltb_lt; lia).
    eapply evtF_mono.
    + eapply (read_rest_eqA RNG RIMG _ errv a1 fd n (nth (Z.to_nat p0) (nth 0 (s_tab s) []) 0) lo r e' bs s' junk MODEL).
      all: first [exact SC1 | exact ERR | exact ST | exact LO | exact FR | reflexivity | exact FD | (right; exact XR)
                 | exact NR | exact DST1 | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SEP4 | exact TP | exact CTX1 | exact BAS1 | exact RTAC | exact RSTK | exact RERR
                 | (clear - LO; lia)
                 | (cbv beta; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256;
                    rewrite (Z.mod_small _ 256 XR); rewrite (land255_id _ XR); reflexivity)
                 | (cbv beta; apply zext_byte; exact XR)].
    + intros ms' HP. unfold tramp_sys_read_postA in HP |- *.
      destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      EQ & MU' & WM' & MI' & ST' & SC' & ER' & BF').
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ MU MU') |]. split; [exact (wmono_trans psegsAUS _ _ _ WM WM') |].
      exact (conj MI' (conj ST' (conj SC' (conj ER' BF')))).
Qed.

End RtA.

Theorem tramp_sys_readSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), TrampSysStmt3SAU.tramp_sys_readSAU_stmt3.
Proof. intros rc. exact (@tramp_sys_readSAU_walk rc). Qed.
