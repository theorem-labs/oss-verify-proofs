(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Module G := ser_gz_kind_SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZSerS DescriptorStream.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_fd_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU SerializerStateAU SerializerScalarsAU SerializerSetupAU DescriptorCellsAU DescriptorWalkAU DescriptorQueryAU DescriptorLocalsAU.
Module Ge := SerializerGeometryAU.
Module St := SerializerStateAU.
Module Sc := SerializerScalarsAU.
Module Loc := DescriptorLocalsAU.
Module Dw := DescriptorWalkAU.
Module Qu := DescriptorQueryAU.
Module M := DescriptorStream.
Section Descriptor.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (L:ABase.alayout)(st:AsanCtrl.astate)(LB:list ABase.ablock)
  (R:footprint)(SPF f S lo W:Z)(initial:mem)(hdr:word)(sav:list cell)
  (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)(n:Z).
Let sp:=SPF + -160.
Let q:=shadow_of f.
Let fd:=ZSerS.zsers_i32 n.
Let sy:=DslZlibS.zt_sys (DState.d_t d).
Let BL:=fb f::LB.
Let frame:=St.frame AI L st LB R SPF f S lo W initial hdr sav.
Let stage:=Loc.current AI L st LB R SPF f S lo W initial hdr sav.
Variable (HSM : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0)
   (FREL:FrameA.fake_release_a (AMalloc_iface.AHEAP AI))(FLAG:FrameFlagA.fake_flag_a AI).
Hypothesis NS : Z.of_nat (cells_size sav)=104.
Hypothesis F64 : f mod 64=0.
Hypothesis GE : Ge.geom SPF f S lo W.
Hypothesis PROT : Ge.protect L LB SPF f S lo.
Hypothesis F0 : frame [] initial.
Hypothesis STORE : SerializerSetupAU.storage initial SPF f d.
Hypothesis RF : rng R f 512.
Hypothesis RQ : rng R q 64.
Hypothesis RSP : rng R sp 160.
Local Ltac numeric := pose proof GE as nums; unfold Ge.geom,G.gz_geom_data in nums;
  try unfold sp,q in *; cbn [disjoint_from csize cells_size Nat.add fst snd app] in *;lia.
Local Ltac ranges := repeat (apply Forall_cons; [unfold Ge.ranges,Loc.touches; cbn [fst snd]; numeric|]); apply Forall_nil.
Local Ltac sb := cbn [disjoint_from cells_size csize Nat.add];numeric.
Local Lemma latest s m a : frame s m ->
  In a [f+32;f+48;f+64;q+4;q+6;q+8;q+26;q+30;q+32] ->
  exists b, rw_cells psegsAUS m a [C1 b].
Proof.
 intros FR A. pose proof (St.mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR) as WM.
 pose proof STORE as C. replace SPF with (sp+160) in C by (unfold sp;lia).
 destruct (DescriptorCellsAU.start initial sp f d C) as (tag & yes & clo & off & fl & cx & pv & ph & T & Y & X & _ & _ & _ & _ & _ & Q4 & Q6 & Q8 & Q26 & Q30 & Q32).
 cbn [In] in A. repeat destruct A as [<-|A]; try contradiction.
  all: eapply Loc.writable_byte; [numeric|first [exact X|exact Y|exact T|exact Q4|exact Q6|exact Q8|exact Q26|exact Q30|exact Q32]|exact WM].
Qed.
Variables (FR:bvmap 5 word)(fc:bv 32)(gp:word).
Definition returned info r (ms:machine_state) :=
 exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m,
 ms=MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize+0x5a4))) (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp)
        (wz r) a1 a2 a3 a4 a5 a6 a7 (wz q) (wz f) (wz S) (wz(f+48)) (wz fd) (wz (addr! (AddrAUS.a_dsl_serialize_4+20))) (wz(f+208)) (wz f) (wz (f+64)) (wz SHB) t3 t4 t5 t6)
        FR (wz (addr! (AddrAUS.f_dsl_serialize+0x5a4))) fc None m (seg_rom psegsAUS) /\ stage info [] m.
Lemma start p r info ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 :
  SysState.sysm_fd_info sy fd=(r,info) ->
  evtF psegsAUS R (returned info r)
  (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) (wz 5) a1 a2 a3 a4 a5 a6 a7 (wz q) (wz f) (wz S) (wz p) (wz n) (wz 5) s8 (wz f) s10 (wz SHB) t3 t4 t5 t6)
    FR (wz A_serfrSAU.A_SER_DISP) fc None initial (seg_rom psegsAUS)).
Proof.
  intro MODEL. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F0) as PR.
  pose proof PR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & MI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CS & _ & RI & _).
  pose proof STORE as CO. replace SPF with (sp+160) in CO by (unfold sp;lia).
  destruct (DescriptorCellsAU.start initial sp f d CO) as (tag & ok & clo & off & fl & cx & p0 & p1 & TAG & OK & CLO & OFF & FL & CX & P & Q & B4 & B6 & B8 & B26 & B30 & B32).
  eapply evtF_cut; [eapply Dw.dispatch; eassumption|]. intros ms (j & ->).
  eapply evtF_cut; [eapply Dw.prepare;first [eassumption|numeric]|].
  intros ms (m1 & -> & U1 & W1 & I1 & Q26 & O0 & Q30 & ZF & Q32 & ZC & PTR1 & PTR2).
  rewrite M.narrow. fold fd.
  assert (SC1 : A_serU32A.scellsA m1 S []) by (eapply Loc.scells_preserved;[exact CS|exact U1|exact W1|sb]).
  assert (S1 : frame [] m1) by (eapply St.raw;first [eassumption|ranges]).
  assert (SYS1 : TrampSysStmtSAU.sys_cells m1 sy).
  { eapply SysCellsP.sys_cells_magree;[exact (DrvAgree.magree_of_munch _ _ _ _ U1 W1)| |exact (proj2 (proj2 (proj2 STORE)))].
    intros x B. assert (END : TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi) by (vm_compute;congruence).
    cbn [outside fst snd];repeat split;try exact I;numeric. }
  pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST1 & _).
  eapply evtF_cut; [eapply Qu.query with (r:=r)(info:=info)(lo:=lo)(n:=n)(f:=f);first [eassumption|numeric]|].
  intros ms (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & m2 & -> & U2 & W2 & I2 & FO).
  rewrite ret_pc_even by (vm_compute;easy).
  assert (SC2 : A_serU32A.scellsA m2 S []) by (eapply Loc.scells_preserved;[exact SC1|exact U2|exact W2|sb]).
  assert (S2 : frame [] m2) by (eapply St.raw;first [eassumption|ranges]).
  apply evtF_done. exists v0,v1,v2,w1,w2,w3,w4,w5,w6,w7,v3,v4,v5,v6,m2.
  split;[reflexivity|]. split;[exact S2|].
  split;[eapply rw_cells_transport;[exact PTR1|exact U2|exact W2|sb]|].
  split;[eapply rw_cells_transport;[exact PTR2|exact U2|exact W2|sb]|exact FO].
Qed.
Definition resumed pc s5 s6 s7 s8 s10 s11 info acc (ms:machine_state) :=
  exists r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m,
   ms=MS (mkR r1 (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) a0 a1 a2 a3 a4 a5 a6 a7
    (wz q) (wz f) (wz S) s5 s6 s7 s8 (wz f) s10 s11 t3 t4 t5 t6)
    FR (wz pc) fc None m (seg_rom psegsAUS) /\ stage info acc m.
Lemma u32_step info s m v pc t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 :
  stage info s m -> 0<=pc<2^64 -> pc mod 2=0 ->
  evtF psegsAUS R (resumed pc s5 s6 s7 s8 s10 s11 info (s++DslState.ser_u32 v))
   (MS (mkR (wz pc) (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) (wz S) (wz v) a2 a3 a4 a5 a6 a7
    (wz q) (wz f) (wz S) s5 s6 s7 s8 (wz f) s10 s11 t3 t4 t5 t6)
    FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)).
Proof.
  intros CUR P0 PE. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 CUR)) as PR.
  eapply evtF_cut; [eapply (Sc.u32 AI HSM FREL FLAG L st BL R S sp lo W);exact PR|].
  intros ms (r1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & y28 & y29 & y30 & y31 & m' & -> & PR' & MU & WM & FK).
  rewrite ret_pc_even by assumption. apply evtF_done.
  exists r1,y5,y6,y7,v0,v1,v2,v3,v4,v5,v6,v7,y28,y29,y30,y31,m'. split;[reflexivity|].
  eapply Loc.child; eassumption.
Qed.
Lemma byte_step info s m i off b pc t0 t1 t2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 :
  stage info s m -> 0<=i<64 -> off=8*i ->
  rw_cells psegsAUS m (f+off) [C1 b] -> rw_cells psegsAUS m (q+i) [C1 (Z_to_bv 8 1)] ->
  0<=pc<2^64 -> pc mod 2=0 ->
  evtF psegsAUS R (resumed pc s5 s6 s7 s8 s10 s11 info (s++[bv_unsigned b]))
   (MS (mkR (wz pc) (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) (wz S) (wz (f+off)) (wz 1) a3 a4 a5 a6 a7
    (wz q) (wz f) (wz S) s5 s6 s7 s8 (wz f) s10 s11 t3 t4 t5 t6)
    FR (wz AddrAUS.f_dsl_ser_bytes) fc None m (seg_rom psegsAUS)).
Proof.
  intros CUR B ND CB SB P0 PE. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 CUR)) as PR.
  assert (EQ : shadow_of (f+off)=q+i) by (unfold q;rewrite !ShzArithA.shadow_of_div;clear - ND F64;Z.div_mod_to_equations;lia).
  eapply evtF_cut.
  { eapply (Sc.byte AI L st BL R S sp lo W); first [exact PR|exact CB|rewrite EQ;exact SB|solve [numeric]
    |eapply rng_sub;[exact RF|lia|lia]|rewrite EQ;eapply rng_sub;[exact RQ|lia|lia]|clear - F64 ND;Z.div_mod_to_equations;lia]. }
  intros ms (r1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & y28 & y29 & y30 & y31 & m' & -> & SC & MU & WM & MI).
  rewrite ret_pc_even by assumption. apply evtF_done.
  exists r1,y5,y6,y7,v0,v1,v2,v3,v4,v5,v6,v7,y28,y29,y30,y31,m'. split;[reflexivity|].
  eapply Loc.raw;first [eassumption|ranges].
Qed.
Local Lemma raw_same D info s m m' : stage info s m -> munch D m m' ->
 wmono psegsAUS m m' -> mem_inv psegsAUS m' -> Forall (fun p:Z*Z=>Loc.touches SPF f S (fst p) (snd p)) D ->
 disjoint_from D S 20 -> stage info s m'.
Proof.
 intros CUR MU WM MI TOUCH DS. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 CUR))
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC & _).
 eapply Loc.raw; first [eassumption|eapply Loc.scells_preserved;eassumption].
Qed.
Local Ltac stage_mi CUR := let H:=fresh "Inv" in
  pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 CUR)) as H;
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
Local Ltac temp a CUR :=
  let b:=fresh "old" in let B:=fresh "cell" in
  let T:=type of CUR in lazymatch T with stage _ ?s ?m => destruct (latest s m a (proj1 CUR) ltac:(cbn [In];repeat first [left;reflexivity|right])) as (b & B) end.
Definition prefix_result r info := resumed (addr! (AddrAUS.f_dsl_serialize+0x5fc)) (wz (f+48)) (wz fd)
 (wz (if r=?0 then 1 else 0)) (wz(f+208)) (wz(-8)) (wz r) info (M.prefix n (bv_unsigned (Z_to_bv 8 (if r=?0 then 1 else 0)))).
Lemma prefix r info ms : r=0 \/ r= -1 -> returned info r ms -> evtF psegsAUS R (prefix_result r info) ms.
Proof.
 intros RET (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & C).
 stage_mi C. temp (f+64) C. temp (q+8) C.
 eapply evtF_cut; [eapply Dw.tag; first [eassumption|numeric]|].
 intros ms (m1 & -> & MU1 & WM1 & MI1 & TAG & ONE).
 assert (C1 : stage info [] m1) by (eapply raw_same;first [eassumption|ranges|sb]).
 eapply evtF_cut.
 { eapply (byte_step info [] m1 8 64 (Z_to_bv 8 70));first [eassumption|reflexivity|vm_compute;easy]. }
 intros ms (r1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & y28 & y29 & y30 & y31 & m2 & -> & C2).
 change (stage info [70] m2) in C2. stage_mi C2. temp (q+8) C2.
 eapply evtF_cut;[eapply Dw.number;first [eassumption|numeric]|].
 intros ms (m3 & -> & MU3 & WM3 & MI3 & _).
 assert (C3 : stage info [70] m3) by (eapply raw_same;first [eassumption|ranges|sb]).
 eapply evtF_cut.
 { eapply (u32_step info [70] m3 fd);first [eassumption|vm_compute;easy]. }
 intros ms (r2 & z5 & z6 & z7 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & z28 & z29 & z30 & z31 & m4 & -> & C4).
 stage_mi C4. temp (q+6) C4. temp (f+48) C4.
 eapply evtF_cut;[eapply Dw.presence;first [eassumption|numeric]|].
 intros ms (m5 & -> & MU5 & WM5 & MI5 & SH & PRESENT).
 assert (C5 : stage info ([70]++DslState.ser_u32 fd) m5) by (eapply raw_same;first [eassumption|ranges|sb]).
 unfold prefix_result, M.prefix.
 eapply (byte_step info ([70]++DslState.ser_u32 fd) m5 6 48);first [eassumption|reflexivity|vm_compute;easy].
Qed.

Definition releasing stream (ms:machine_state) :=
  exists r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s11 t3 t4 t5 t6 m,
    ms=MS (mkR r1 (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) a0 a1 a2 a3 a4 a5 a6 a7
      (wz q) (wz f) (wz S) s5 s6 s7 s8 (wz f) (wz (-8)) s11 t3 t4 t5 t6)
      FR (wz (addr! (AddrAUS.f_dsl_serialize+0x65c))) fc None m (seg_rom psegsAUS) /\ frame stream m.
Definition finished stream (ms:machine_state) :=
  exists r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s11 t3 t4 t5 t6 m,
    ms=MS (mkR r1 (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) a0 a1 a2 a3 a4 a5 a6 a7
      (wz q) (wz f) (wz 0) s5 s6 s7 s8 (wz f) (wz (-8)) s11 t3 t4 t5 t6)
      FR (wz A_serfrSAU.A_SER_TAIL) fc None m (seg_rom psegsAUS) /\ frame stream m.
Lemma release stream ms : releasing stream ms -> evtF psegsAUS R (finished stream) ms.
Proof.
 intros (r1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s5 & s6 & s7 & s8 & s11 & t3 & t4 & t5 & t6 & m & -> & C).
 destruct (latest stream m (q+26) C ltac:(cbn [In];repeat first [left;reflexivity|right])) as (b26 & B26).
 destruct (latest stream m (q+30) C ltac:(cbn [In];repeat first [left;reflexivity|right])) as (b30 & B30).
 destruct (latest stream m (q+32) C ltac:(cbn [In];repeat first [left;reflexivity|right])) as (b32 & B32).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)
   as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC & _).
 eapply evtF_cut;[eapply Dw.release;first [eassumption|numeric]|].
 intros ret (m' & -> & MU & WM & MI' & _).
 apply evtF_done. do 22 eexists. split;[reflexivity|].
 eapply St.raw;first [eassumption|eapply Loc.scells_preserved;[exact SC|exact MU|exact WM|sb]|ranges].
Qed.

Lemma absent ms : SysState.sysm_fd_info sy fd=(-1,None) -> prefix_result (-1) None ms ->
 evtF psegsAUS R (releasing (ZSerS.ser_fdS (DState.d_t d) n)) ms.
Proof.
 intros MODEL (r1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & C).
 change (stage None (M.prefix n 0) m) in C. stage_mi C. temp (q+6) C.
 eapply evtF_cut; [eapply Dw.absent;first [eassumption|numeric]|]. intros ret (m' & -> & MU & WM & MI & _).
 assert (C' : stage None (M.prefix n 0) m') by (eapply raw_same;first [eassumption|ranges|sb]).
 apply evtF_done. do 22 eexists. split;[reflexivity|]. rewrite <-(M.absent _ _ MODEL); exact (proj1 C').
Qed.
Lemma present off flags cx ms : SysState.sysm_fd_info sy fd=(0,Some(off,flags,cx)) ->
 prefix_result 0 (Some (off,flags,cx)) ms -> evtF psegsAUS R (releasing (ZSerS.ser_fdS (DState.d_t d) n)) ms.
Proof.
 set (I:=Some(off,flags,cx)). intros MODEL (r1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & C).
 set (s:=M.prefix n 1). change (stage I s m) in C.
 stage_mi C. temp (q+6) C. pose proof (proj2 C) as (_ & _ & OFF & _).
 eapply evtF_cut;[eapply Dw.present;first [exact OFF|eassumption|numeric]|].
 intros ret (m1 & -> & MU1 & WM1 & MI1 & _). assert (C1 : stage I s m1) by (eapply raw_same;first [eassumption|ranges|sb]).
 eapply evtF_cut;[eapply (u32_step I s m1);first [eassumption|vm_compute;easy]|].
 intros ret (r2 & r2_5 & r2_6 & r2_7 & r2_10 & r2_11 & r2_12 & r2_13 & r2_14 & r2_15 & r2_16 & r2_17 & r2_28 & r2_29 & r2_30 & r2_31 & m2 & -> & C2).
 set (s2:=s++DslState.ser_u32 (bv_swrap 32 (off mod 2^64+0))). change (stage I s2 m2) in C2.
 eapply evtF_cut;[eapply Dw.high|]. intros ret ->.
 eapply evtF_cut;[eapply (u32_step I s2 m2);first [eassumption|vm_compute;easy]|].
 intros ret (r3 & r3_5 & r3_6 & r3_7 & r3_10 & r3_11 & r3_12 & r3_13 & r3_14 & r3_15 & r3_16 & r3_17 & r3_28 & r3_29 & r3_30 & r3_31 & m3 & -> & C3).
 set (s3:=s2++DslState.ser_u32 (Z.shiftr (bv_signed (wz off)) 32)). change (stage I s3 m3) in C3.
 pose proof (proj2 C3) as (PTR & _ & _ & FL & _).
 eapply evtF_cut.
 { eapply Dw.flags with (flag:=flags)(rsp:=sp)(f:=f);try eassumption; try solve [numeric | eapply rng_sub;[exact RSP|numeric|numeric]].
  }
 intros ret ->.
 eapply evtF_cut;[eapply (u32_step I s3 m3);first [eassumption|vm_compute;easy]|].
 intros ret (r4 & r4_5 & r4_6 & r4_7 & r4_10 & r4_11 & r4_12 & r4_13 & r4_14 & r4_15 & r4_16 & r4_17 & r4_28 & r4_29 & r4_30 & r4_31 & m4 & -> & C4).
 set (s4:=s3++DslState.ser_u32 (bv_swrap 32 (bv_unsigned (wz flags)))). change (stage I s4 m4) in C4.
 pose proof (proj2 C4) as (_ & PTR4 & _ & _ & CX).
 pose proof (Loc.low_byte _ _ _ CX) as CB. stage_mi C4. temp (f+32) C4. temp (q+4) C4.
 eapply evtF_cut;[eapply Dw.cloexec;first [exact PTR4|exact CB|eassumption|numeric]|]. intros ret (m5 & -> & MU5 & WM5 & MI5 & QS & VAL).
 assert (C5 : stage I s4 m5) by (eapply raw_same;first [eassumption|ranges|sb]).
 eapply evtF_cut; [eapply (byte_step I s4 m5 4 32);first [eassumption|reflexivity|vm_compute;easy]|].
 intros ret (r6 & r6_5 & r6_6 & r6_7 & r6_10 & r6_11 & r6_12 & r6_13 & r6_14 & r6_15 & r6_16 & r6_17 & r6_28 & r6_29 & r6_30 & r6_31 & m6 & -> & C6).
 set (s6:=s4++[bv_unsigned (Z_to_bv 8 cx)]). change (stage I s6 m6) in C6.
 stage_mi C6. temp (q+4) C6.
 eapply evtF_cut;[eapply Dw.cloexec_shadow;first [eassumption|numeric]|]. intros ret (m7 & -> & MU7 & WM7 & MI7 & _).
 assert (C7 : stage I s6 m7) by (eapply raw_same;first [eassumption|ranges|sb]).
 apply evtF_done. do 22 eexists. split;[reflexivity|]. rewrite <-(M.present _ _ _ _ _ MODEL). exact (proj1 C7).
Qed.
Lemma descriptor p ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6 :
  evtF psegsAUS R (finished (ZSerS.ser_fdS (DState.d_t d) n))
  (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 (wz SPF) (wz sp) (wz 5) a1 a2 a3 a4 a5 a6 a7 (wz q) (wz f) (wz S) (wz p) (wz n) (wz 5) s8 (wz f) s10 (wz SHB) t3 t4 t5 t6)
    FR (wz A_serfrSAU.A_SER_DISP) fc None initial (seg_rom psegsAUS)).
Proof.
 destruct (ser_fd_raw_SU.fd_info_cases sy fd) as [E|(off & fl & cx & E)].
 - eapply evtF_cut;[eapply start;exact E|]. intros ms H. eapply evtF_cut;[apply (prefix (-1) None ms (or_intror eq_refl) H)|].
   intros ms' H'. eapply evtF_cut;[apply (absent ms' E H')|exact (release _)].
 - eapply evtF_cut;[eapply start;exact E|]. intros ms H. eapply evtF_cut;[apply (prefix 0 (Some(off,fl,cx)) ms (or_introl eq_refl) H)|].
   intros ms' H'. eapply evtF_cut;[apply (present off fl cx ms' E H')|exact (release _)].
Qed.
End Descriptor.
