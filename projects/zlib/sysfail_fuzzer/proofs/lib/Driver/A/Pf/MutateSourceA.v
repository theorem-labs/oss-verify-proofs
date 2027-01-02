(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RealOutFrameA InflateCopyBodyA MutateModeA
  MutateSpillsA GzipFreadSpillA FileHeapA SA_A27_s2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA DriverSyncUnwindA.
Import ListNotations. Local Open Scope Z_scope.
Module Mode := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateModeA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.RealOutFrameA.
Module Spills := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateSpillsA.
Module Slots := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipFreadSpillA.
Section Source.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation mutate := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
Definition offset_return : Z := addr! (AddrAS.f_dsl_step+0x2c9c).
Definition saved F (mx:mem) (bit:bool) (mode:N) (pv:Z) := rw_cells psegsAS mx (ac_s1 F+48) [C8 (wz pv)] /\ rw_cells psegsAS mx (ac_s1 F+64) [C8 (wz (Z.b2z bit))] /\ rw_cells psegsAS mx (ac_s1 F+72) [C8 (wz (MutateModel.kind bit));C8 (wz (Z.of_N mode))].
Definition payload R mx pv (e:handle zobj) (bs:list Z) :=
  (exists o,h_p e=Some o /\ DslZlibS.zobj_bytes o=bs) /\ h_n e=zlength bs /\
  Forall (fun b=>0<=b<256) bs /\ zlength bs<=SysState.FILE_MAX /\
  bytes_at psegsAS mx pv (to_bytes bs) /\ TrampSysStmt2SA.buf_asanA mx R pv (zlength bs).
Definition remaining := forall F FB sv R d0 dx s m mx cx bit mode (raw:Z) i e pv bs
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
  InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> arm_roomA d0 -> gz_roomSA d0 -> dinv d0 ->
  DriverRuntimeKitA.kit m -> DriverSlotsA.slot F -> DriverCallerFrameA.at_arm F sv m -> DriverSyncUnwindA.ready AI F FB sv m ->
  MutateModel.source d0=(bit,mode,Some (i,e),dx) -> dinv dx -> 0<=raw<256 -> mode=(Z.to_N raw mod 3)%N ->
  (i<16)%N -> e=nthN i (d_h dx) h_empty -> h_kind e=MutateModel.kind bit -> HP (h_p e) pv ->
  pv=nthN i (pws cx) 0 -> 0<pv<2^64 -> 0<h_n e<2^64 -> payload R mx pv e bs ->
  MemInvAc LR HP AI (arm_ctxA F FB) R dx s mx cx -> Frame.frame F FB sv mx (wz (h_n e)) -> dfkA FB mx ->
  kept F FB m mx -> saved F mx bit mode pv -> frm0 fc ->
  implMDA R (mutate d0) s (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R'
    /\ arm_postSA LR HP AI F FB 27 d0 m sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms')
    (MS (arm_regsSA F FB (wz 2) (wz offset_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
      a1 a2 a3 a4 a5 a6 a7 (wz (h_n e)) (wz (shadow_of (V_A F+16))) (wz (shadow_of (V_A F+32))) (wz (V_A F+16)) (wz (V_A F+32)) (wz SHB) t3 t4 t5 t6) fr (wz AddrAS.f_dsl_u16) fc None mx (seg_rom psegsAS)).
Theorem through : remaining -> Mode.remaining resv.
Proof.
  intros next F FB sv R d0 d s m c bit mode raw  ctx fp room gz valid kit slot caller extra raw_bound chosen
    i e dx nx mx cx pv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc selected state vm small index tag _ hp
    positive addr size current frame fake preserved spills round.
  pose proof ctx as (ok & top & block & len & reserve).
  assert (index':e=nthN i (d_h dx) h_empty) by (rewrite state;exact index).
  assert (addr':pv=nthN i (pws cx) 0) by (rewrite vm;exact addr).
  pose proof (MutateOperands.source_valid d0 bit mode _ dx valid selected) as valid'.
  pose proof (Frame.pack F FB sv mx _ frame) as packed.
  assert (slots:Slots.state F FB R dx s mx cx sv) by exact (conj fp (conj current (conj packed fake))).
  assert (context:Slots.ctx F FB sv) by exact (conj ok (conj top (conj block len))).
  destruct (Slots.cell F FB R dx s mx cx sv 48 context slots ltac:(lia)) as (_ & _ & mi & _ & _ & w1 & cell1).
  destruct (Slots.cell F FB R dx s mx cx sv 64 context slots ltac:(lia)) as (_ & _ & _ & _ & _ & w2 & cell2).
  pose proof frame as (p & j & _ & hsize & _).
  pose proof ok as (_ & low & depth & _ & _ & _ & _ & ceiling & _).
  pose proof (@ATOP_lo rc) as atop. pose proof (InflateCopyBodyA.hn_num23 resv F FB sv ctx) as (lower & upper & align).
  assert (high:HIGHMEM_LO<=ac_s1 F) by (unfold HIGHMEM_LO,ATOP_MIN,ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (range:rng R (ac_s1 F+48) 72).
  { eapply ExecF.rng_sub';[exact (proj1 fp)|]. unfold ARM_STACK_A,SA_DS_FRAME in *;lia. }
  apply InflateCopyBodyA.implMDA_prefix23. unfold arm_regsSA.
  eapply (SA_A27_s2.sa27_s2 _ R (ac_s1 F) (ac_s1 F) (V_A F) (Z.b2z bit) pv (h_n e) mx fr fc w1 w2);
    first [eassumption|lia|idtac].
  intros _ _ m1 ptr1 bit1 written mono mi1.
  assert (changed:munch (Spills.changes F) mx m1).
  { eapply munch_weaken;[|exact written]. intros x out;cbn [Spills.changes outside] in *;intuition lia. }
  destruct (Spills.keep F FB sv R dx s mx m1 cx _ ok top block current frame fake changed mono mi1)
    as (current1 & frame1 & fake1 & kept1).
  destruct (FileHeapA.bytes_in_handle F FB R dx s m1 cx pv i e ok top current1 valid' small index'
    ltac:(rewrite tag;destruct bit;[right|left];reflexivity) addr') as (o & bs & obj & shape & count & bytes & limit & contents).
  destruct (contents m1 (munch_refl _ _) (wmono_refl _ _)) as (data & asan & _).
  assert (body:payload R m1 pv e bs).
  { split;[exists o;split;[exact obj|destruct shape as [->| ->];reflexivity]|].
    exact (conj count (conj bytes (conj limit (conj data asan)))). }
  apply ExecF.evtF_done. eapply (next F FB sv R d0 dx s m m1 cx bit mode raw i e pv bs);
    first [eassumption|eapply InflateCopyBodyA.presFA_trans23;[exact preserved|exact kept1]|unfold saved;split;[exact ptr1|];split;[exact bit1|];
      eapply rw_cells_transport;[exact spills|exact written|exact mono|];cbn [disjoint_from cells_size csize fst snd];intuition lia].
Qed.
End Source.
