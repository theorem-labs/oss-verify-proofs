(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcScratchAU GzipGetcInvokeAU GzipReadStaticCallAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) f 64).
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation heap := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition read_at (D:Z) (g:gzst) (n p b:Z) : Prop :=
  ltac:(let full:=eval hnf in (GzipReadStaticCallAU.at_handle_pinned resv D g n) in
    lazymatch full with forall x, @?rest x =>
      let at_handle:=eval cbv beta in (rest p) in
      let parameterized:=eval pattern AddrAUS.d_sc_io in at_handle in
      lazymatch parameterized with ?at_buffer _ => exact (at_buffer b) end
    end).

Lemma from_public D g n p b : GzipGetcInvokeAU.specification resv D -> read_at D g n p b.
Proof.
  intros native address count width f sf fuel skip L R d st lb lib fk m
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B _.
  exact (native p g (wz b) (wz n) b n address count width f sf fuel skip L R d st lb lib fk m
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B).
Qed.

Theorem from_stack D (eligible:gzst->Prop)
    (native:forall g p fb, gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g -> eligible g -> 0<fb -> fb mod 64=0 -> read_at D g 1 p (fb+32)) :
  GzipGetcInvokeAU.service resv D (fun g=>GzipGetcInvokeAU.conditions g /\ eligible g).
Proof.
  intros L R mm st d lb lib fk lo bound fb q tp fc p g fuel skip_fuel gp t0 t1 t2 a3 a4 a5 a6 a7
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q dest ret entered pin' present live aligned geo shadow safe limit unsigned pos mode [[retry init] selected] bounded dpre f_ok sf_ok next.
  pose proof (proj1 (proj2 entered)) as thread_ok.
  assert (hp:heap L R (ModelA.psa_m st) (fake fb::blocks lb lib fk) mm).
  { unfold blocks. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact (proj1 (proj1 entered))]. }
  destruct (GzipGetcScratchAU.buffer_live L R mm (ModelA.psa_m st) lb lib fk fb d p g q D bound live aligned geo hp shadow present safe limit)
    as (buf & tls & positive & locale & frame & client). fold dest in buf,tls,positive,locale,frame,client.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ geo) as (_ & _ & _ & ceiling).
  assert (ud:bv_unsigned (wz dest)=dest) by (apply wa_unsigned;unfold dest;lia).
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct (proj2 present) as (ids & members & injective). split;[exact ids|]. split;[|exact injective].
    intros b inside. destruct (members b inside) as (k & mapped & listed). exists k;split;[exact mapped|apply in_or_app;now right]. }
  pose proof (native g p fb mode (conj retry init) selected live aligned ud eq_refl ltac:(unfold GzReadM.GZ_RD_LEN_MAX;lia) fuel skip_fuel f_ok sf_ok
    L R d st lb lib (fake fb::fk) mm ret (wz q) gp tp t0 t1 t2 x0 x1 (wz p) (wz dest) (wz 1) a3 a4 a5 a6 a7
    x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr fc lo bound pin') as called.
  destruct ((proj1 (proj2 (proj1 present))) mode) as (rh & wq & ui & wb & copy).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - apply called.
    + split;[apply wa_unsigned;lia|auto].
    + exact entered.
    + exact (proj1 (proj1 present)).
    + exact owned.
    + repeat first [exact rh|exact wq|exact ui|exact wb|exact copy|exact (GzipGetcInvokeAU.msgok mm d lib p g present)|exact bounded|
         solve [lia]|exact retry|exact init|split].
    + exact dpre.
    + rewrite thread_ok in pin' |- *. repeat first [exact buf|exact tls|exact positive|exact locale|exact (proj1 pin')|exact GzCallInstSAU.gzc_errno_alignA|split].
    + now rewrite unsigned.
    + now rewrite unsigned.
  - intros [[bytes g'] d'] st' R' ms (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & fr' & fc' & mf & lib' &
      -> & after & listed & members & kept & rep & buffer & mapped & allocated & count).
    replace (ret_pc ret) with ret by (apply bv_eq;reflexivity).
    eapply next; eassumption.
Qed.
End Read.
