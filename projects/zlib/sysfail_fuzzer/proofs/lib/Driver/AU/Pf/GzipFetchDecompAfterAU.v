(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzLeafStateAU GzCallAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchDecompResumeAU GzipLookReturnedAU GzipFetchGzipIssueAU GzipReadFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Resume:=GzipFetchDecompResumeAU. Module Loop:=Resume.F.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition caller_link (look:bool):=wz (AddrAUS.f_gz_fetch+(if look then 444 else 424)).
Definition rest (look:bool) (f n:nat) (code:Z) (h:gzst) (hk:ZHooksS.gzhooks ZHooksS.zgS) :=
  if code=? -1 then ZIface.sret (-1,h) else if (look && (gz_how h=?LOOK))%bool then ZIface.sret (0,h)
  else GzFetchModelP.fagain f n h hk.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Variables (p top lo:Z) (R:footprint) (m:word->option byte)
 (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Notation q:=(top-192).
Local Notation returned code v := (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz code) v b2 b3 b4 b5 b6 b7
  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom img)).
Local Notation repeated site x y k := (MS (mkR site (wz q) gp tp t0 t1 t2 (wz p) c1 x y b2 b3 b4 b5 b6 b7
  c2 c3 c4 c5 c6 c7 k c9 c10 c11 t3 t4 t5 t6) fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom img)).
Theorem select (look:bool) L st d lb lib fk fuel n code h pad P :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m ->
  rep m (bmapA (DState.d_blocks d) lib) p h -> GzReadM.gz_rhinv h -> (code= -1 \/ code=0) ->
  Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> Loop.locals p q m ->
  GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 192 top ->
  mem_inv img m -> stk img m lo q -> rw_cells img m q (CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  (forall v, stk img m lo top -> P ((code,h),d) st R (returned code v)) ->
  (forall x y k,code=0 -> (look=true -> gz_how h<>LOOK) -> gz_have h=0 -> (gz_eof h=0 \/ 0<gz_avail_in h) -> Loop.registers p c1 c2 c3 c4 c5 c6 c7 k c9 c10 c11 ->
    impl R (lift (GzFetchModelP.floop fuel n h) d) st P (repeated (caller_link look) x y k)) ->
  impl R (lift (rest look fuel n code h) d) st P
    (MS (mkR (caller_link look) (wz q) gp tp t0 t1 t2 (wz p) c1 (wz code) b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
      fr (ret_pc (caller_link look)) fc None m (seg_rom img)).
Proof.
  intros heap physical rh status regs locals geo foot valid stack saved finish again.
  destruct (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p h heap physical rh)
    as (block & ptrfp & _ & how & input & _).
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA _ _ m _ p h physical (proj1 rh)) as (_ & eof & _).
  assert (have:rw_cells img m p [C4 (wz (gz_have h))]).
  { destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & data & _).
    pose proof (GzqRepCellsP.rw_cells_slice img m p _ 0 1 data) as field.
    change (rw_cells img m (p+0) [C4 (wz (gz_have h))]) in field;now rewrite Z.add_0_r in field. }
  pose proof (GzReadM.gz_rhinv_want h rh) as [_ max].
  pose proof rh as (_ & _ & _ & count & cover & avail & _ & _ & _ & ended & _).
  assert (bound:0<=gz_have h<2^31) by (destruct (Z_lt_dec 0 (gz_have h)) as [pos|];[specialize (cover pos)|];lia).
  assert (mode:(if look then -2^31<=gz_how h<2^31 /\ rw_cells img m (p+72) [C4 (wz (gz_how h))] else True)).
  { destruct look;[split;[|exact how]|exact I]. pose proof (proj1 (proj2 rh)) as [->|[->| ->]];unfold LOOK,COPY,GZIP;lia. }
  pose proof (Resume.select p top lo R m ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (caller_link look) gp tp t0 t1 t2
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc look code (gz_have h) (gz_eof h) (gz_avail_in h) pad (gz_how h)
    mode status bound ended ltac:(lia) regs locals block ptrfp have eof input geo foot valid stack saved) as walk.
  assert (pc:ret_pc (caller_link look)=caller_link look).
  { destruct look;unfold caller_link;apply ret_pc_even. all: first [split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity|reflexivity]. }
  rewrite pc.
  destruct status as [->| ->];cbn [Z.eqb] in walk.
  - eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. eapply evtF_mono;[exact walk|].
    intros last (v & -> & end_stack);now apply finish.
  - destruct (look && (gz_how h=?0))%bool eqn:stopped.
    { eapply ZliftSKitA.zliftS_idleA;[unfold rest,LOOK;cbn [Z.eqb];now rewrite stopped|].
      eapply evtF_mono;[exact walk|]. intros last (v & -> & end_stack);now apply finish. }
    assert (changed:look=true -> gz_how h<>LOOK) by (intros -> same;change (gz_how h=0) in same;rewrite same,Z.eqb_refl in stopped;discriminate).
    destruct ((gz_have h=?0) && ((gz_eof h=?0) || (0<?gz_avail_in h)))%bool eqn:more.
    + eapply ZliftTblA.zliftS_eqrunA with (m1:=GzFetchModelP.floop fuel n h).
      * unfold rest,LOOK,GzFetchModelP.fagain;cbn [Z.eqb];now rewrite stopped,more.
      * pose proof (proj1 (Bool.andb_true_iff _ _) more) as [zero active]. apply Z.eqb_eq in zero.
        assert (pending:gz_eof h=0 \/ 0<gz_avail_in h) by
          (destruct (proj1 (Bool.orb_true_iff _ _) active) as [e|i];[left;now apply Z.eqb_eq|right;now apply Z.ltb_lt]).
        unfold impl;eapply SysStepF.implF_from_evtF;eapply evtF_mono;[exact walk|].
        intros last (x & y & k & -> & regs');exact (again x y k eq_refl changed zero pending regs').
    + eapply ZliftSKitA.zliftS_idleA.
      * unfold rest,LOOK,GzFetchModelP.fagain;cbn [Z.eqb];now rewrite stopped,more.
      * eapply evtF_mono;[exact walk|]. intros last (v & -> & end_stack);now apply finish.
Qed.

Theorem run L st d lb lib fk fuel n code bytes h pad P :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m ->
  rep m (bmapA (DState.d_blocks d) lib) p h -> GzReadM.gz_rhinv h -> (code= -1 \/ code=0) ->
  Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> Loop.locals p q m ->
  GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 192 top ->
  mem_inv img m -> stk img m lo q -> rw_cells img m q (CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  (forall v, stk img m lo top -> P ((code,h),d) st R (returned code v)) ->
  (forall x y k,code=0 -> gz_have h=0 -> (gz_eof h=0 \/ 0<gz_avail_in h) -> Loop.registers p c1 c2 c3 c4 c5 c6 c7 k c9 c10 c11 ->
    impl R (lift (GzFetchModelP.floop fuel n h) d) st P (repeated (caller_link false) x y k)) ->
  impl R (lift (GzFetchModelP.frest_decomp fuel n (code,bytes,h)) d) st P
    (MS (mkR (caller_link false) (wz q) gp tp t0 t1 t2 (wz p) c1 (wz code) b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
      fr (ret_pc (caller_link false)) fc None m (seg_rom img)).
Proof.
  intros heap physical rh status regs locals geo foot valid stack saved finish again.
  apply (select false L st d lb lib fk fuel n code h pad P);try assumption.
  intros x y k ok _;exact (again x y k ok).
Qed.
Theorem look L st d lb lib fk fuel n code h pad P :
  AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m ->
  rep m (bmapA (DState.d_blocks d) lib) p h -> GzReadM.gz_rhinv h -> (code= -1 \/ code=0) ->
  Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> Loop.locals p q m ->
  GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 192 top ->
  mem_inv img m -> stk img m lo q -> rw_cells img m q (CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  (forall v, stk img m lo top -> P ((code,h),d) st R (returned code v)) ->
  (forall x y k,code=0 -> (gz_how h<>LOOK) -> gz_have h=0 -> (gz_eof h=0 \/ 0<gz_avail_in h) -> Loop.registers p c1 c2 c3 c4 c5 c6 c7 k c9 c10 c11 ->
    impl R (lift (GzFetchModelP.floop fuel n h) d) st P (repeated (caller_link true) x y k)) ->
  impl R (lift (GzFetchModelP.frest_look fuel n (code,h)) d) st P
    (MS (mkR (caller_link true) (wz q) gp tp t0 t1 t2 (wz p) c1 (wz code) b1 b2 b3 b4 b5 b6 b7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
      fr (ret_pc (caller_link true)) fc None m (seg_rom img)).
Proof.
  intros heap physical rh status regs locals geo foot valid stack saved finish again.
  apply (select true L st d lb lib fk fuel n code h pad P);try assumption.
  intros x y k ok changed;exact (again x y k ok (changed eq_refl)).
Qed.
End Caller.
