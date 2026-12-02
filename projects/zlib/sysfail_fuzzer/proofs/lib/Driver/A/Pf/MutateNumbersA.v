(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateSourceA MutateReadA MutateSpillsA InflateCopyBodyA
 RealOutFrameA SA_A27_s2 SA_A27_s3 GzipFreadSpillA FileHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverSlotsA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA DriverSyncUnwindA.
Import ListNotations. Local Open Scope Z_scope.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateSourceA.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateReadA.
Module Spills := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateSpillsA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.RealOutFrameA.
Module Model := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.
Section Numbers.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation mutate := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
Definition length_return : Z := addr! (AddrAS.f_dsl_step+0x2ca8).
Definition saved F (mx:mem) bit mode pv (off:Z) := Source.saved F mx bit mode pv /\ rw_cells psegsAS mx (ac_s1 F+56) [C8 (wz off)].
Definition remaining := forall F FB sv R d0 dx d1 d2 s m mx cx bit mode (raw:Z) i e pv bs off len
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
  InflateCopyBodyA.ctx23 resv F FB sv -> fpA F R -> arm_roomA d0 -> gz_roomSA d0 -> dinv d0 ->
  DriverRuntimeKitA.kit m -> DriverSlotsA.slot F -> DriverCallerFrameA.at_arm F sv m -> DriverSyncUnwindA.ready AI F FB sv m ->
  MutateModel.source d0=(bit,mode,Some (i,e),dx) -> Model.u16DA dx=(off,d1) -> Model.u16DA d1=(len,d2) ->
  dinv d2 -> 0<=raw<256 -> mode=(Z.to_N raw mod 3)%N -> 0<=off<65536 -> 0<=len<65536 ->
  (i<16)%N -> e=nthN i (d_h d2) h_empty -> h_kind e=MutateModel.kind bit -> HP (h_p e) pv ->
  pv=nthN i (pws cx) 0 -> 0<pv<2^64 -> 0<h_n e<2^64 -> Source.payload R mx pv e bs ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d2 s mx cx -> Frame.frame F FB sv mx (wz (h_n e)) -> dfkA FB mx ->
  kept F FB m mx -> saved F mx bit mode pv off -> frm0 fc ->
  implMDA R (mutate d0) s (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R R'
    /\ arm_postSA LR HP AI F FB 27 d0 m sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms')
    (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz len)
      a1 a2 a3 a4 a5 a6 a7 (wz (h_n e)) (wz (shadow_of (V_A F+16))) (wz (shadow_of (V_A F+32))) (wz (V_A F+16)) (wz (V_A F+32)) (wz SHB) t3 t4 t5 t6) fr (wz length_return) fc None mx (seg_rom psegsAS)).
Theorem through : remaining -> Source.remaining resv.
Proof.
  intros next F FB sv R d0 dx s m mx cx bit mode raw i e pv bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx fp room gz valid kit slot caller extra selected valid0 raw_bound chosen small index tag hp addr positive size body
    current frame fake preserved spills round.
  pose proof ctx as (ok & top & block & len_sv & _).
  pose proof (MutateModel.source_frame d0 bit mode _ dx (proj1 (proj2 (vw_cur _ (di_wf _ valid)))) selected) as progress.
  assert (program:0<zlength (d_prog dx)) by (rewrite (ArmKitPA.mf_progA _ _ _ progress);exact (proj2 room)).
  apply InflateCopyBodyA.implMDA_prefix23.
  eapply (Read.short resv F FB sv R dx s mx cx) with (size:=wz (h_n e));[exact ctx|exact fp|exact current|exact frame|exact fake|exact valid0|exact program|].
  intros ra y1 y2 y3 y4 y5 y6 y7 m1 off pc1 operand1 range1 bounds1 valid1 current1 frame1 fake1 kept1 above1.
  replace (ret_pc (wz Source.offset_return)) with (wz Source.offset_return) by (apply bv_eq;vm_compute;reflexivity).
  pose proof (InflateCopyBodyA.minvc_meminv23 LR HP AI _ _ _ _ _ _ current1) as mi1.
  assert (saved1:Source.saved F m1 bit mode pv).
  { unfold Source.saved in *. destruct spills as (p & b & k). split;[apply above1;[lia|exact p]|]. split;apply above1;first [lia|assumption]. }
  pose proof ok as (_ & low & depth & _ & _ & _ & _ & ceiling & _).
  pose proof (@ATOP_lo rc) as atop. pose proof (InflateCopyBodyA.hn_num23 resv F FB sv ctx) as (_ & upper & _).
  assert (high:HIGHMEM_LO<=ac_s1 F) by (unfold HIGHMEM_LO,ATOP_MIN,ARM_STACK_A,SA_DS_FRAME in *;lia).
  unfold arm_regsSA.
  destruct (GzipFreadSpillA.cell F FB R (sd_pc dx pc1) s m1 (set_pc cx pc1) sv 56
    (conj ok (conj top (conj block len_sv))) (conj fp (conj current1 (conj (Frame.pack _ _ _ _ _ frame1) fake1))) ltac:(lia))
    as (_ & _ & _ & _ & _ & w & cell).
  assert (span:rng R (ac_s1 F+48) 72).
  { eapply ExecF.rng_sub';[exact (proj1 fp)|]. unfold ARM_STACK_A,SA_DS_FRAME in *;lia. }
  eapply (SA_A27_s3.sa27_s3 _ R (ac_s1 F) (ac_s1 F) (V_A F) off m1 fr fc w);first [eassumption|lia|idtac].
  intros m2 ofslot written mono mi2.
  assert (changed:munch (Spills.changes F) m1 m2).
  { eapply munch_weaken;[|exact written]. intros x out;cbn [Spills.changes outside] in *;intuition lia. }
  destruct (Spills.keep F FB sv R (sd_pc dx pc1) s m1 m2 (set_pc cx pc1) _ ok top block current1 frame1 fake1 changed mono mi2)
    as (current2 & frame2 & fake2 & keep2).
  pose proof (InflateCopyBodyA.presFA_trans23 AI _ _ _ _ _ kept1 keep2) as kept12.
  assert (saved2:saved F m2 bit mode pv off).
  { split;[|exact ofslot]. destruct saved1 as (p & b & k).
    split;[eapply rw_cells_transport;[exact p|exact written|exact mono|]|].
    2:split;[eapply rw_cells_transport;[exact b|exact written|exact mono|]|eapply rw_cells_transport;[exact k|exact written|exact mono|]].
    all:cbn [disjoint_from cells_size csize fst snd];intuition lia. }
  eapply (Read.short resv F FB sv R (sd_pc dx pc1) s m2 (set_pc cx pc1)) with (size:=wz (h_n e));
    [exact ctx|exact fp|exact current2|exact frame2|exact fake2|exact valid1|exact program|].
  intros rb z1 z2 z3 z4 z5 z6 z7 m3 len pc2 operand2 range2 bounds2 valid2 current3 frame3 fake3 kept3 above3.
  replace (ret_pc (wz length_return)) with (wz length_return) by (apply bv_eq;vm_compute;reflexivity).
  assert (saved3:saved F m3 bit mode pv off).
  { unfold saved,Source.saved in *. destruct saved2 as ((p & b & k) & n). split;[split;[apply above3;[lia|exact p]|];split;apply above3;first [lia|assumption]|apply above3;[lia|exact n]]. }
  set (d2:=sd_pc (sd_pc dx pc1) pc2) in *. set (c2:=set_pc (set_pc cx pc1) pc2) in *.
  destruct (FileHeapA.bytes_in_handle F FB R d2 s m3 c2 pv i e ok top current3 valid2 small index
     ltac:(rewrite tag;destruct bit;[right|left];reflexivity) addr) as (o & bs' & obj & shape & count & bytes & limit & contents).
  destruct (contents m3 (munch_refl _ _) (wmono_refl _ _)) as (data & asan & _).
  assert (body3:Source.payload R m3 pv e bs').
  { split;[exists o;split;[exact obj|destruct shape as [->| ->];reflexivity]|].
    exact (conj count (conj bytes (conj limit (conj data asan)))). }
  apply ExecF.evtF_done.
  eapply (next F FB sv R d0 dx (sd_pc dx pc1) d2 s m m3 c2 bit mode raw i e pv bs' off len);
    first [eassumption|exact index|exact addr|eapply InflateCopyBodyA.presFA_trans23;[exact preserved|
      eapply InflateCopyBodyA.presFA_trans23;[exact kept12|exact kept3]]].
Qed.
End Numbers.
