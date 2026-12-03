(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipBulkReadFrameAU GzipBulkReadFieldsAU
  GzipReadHaveStartAU GzipBulkReadDispatchAU GzipBulkReadHeadAU GzipBulkReadStackAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Body:=GzipReadFrameAU. Module Reg:=GzipBulkReadFrameAU.
Module Head:=GzipBulkReadHeadAU. Module Dispatch:=GzipBulkReadDispatchAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation pc off:=(wz (AddrAUS.f_gz_read+off)).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Definition target g n:=Dispatch.target (gz_have g) (gz_eof g) (gz_avail_in g) (gz_how g) n (gz_size g).
Lemma choices g n : 0<n<=32768 ->
  (GzReadLoopInvP.C_FETCH n g -> target g n=344) /\
  (GzReadLoopInvP.C_COPYD n g -> target g n=744) /\ (GzReadLoopInvP.C_GZIPD n g -> target g n=784).
Proof.
  intros width. unfold GzReadLoopInvP.C_FETCH,GzReadLoopInvP.C_COPYD,GzReadLoopInvP.C_GZIPD,target,
    Dispatch.target,GzipBulkReadModeAU.target,LOOK,COPY;rewrite Z.min_l by lia.
  repeat split;intros [empty [live tests]];rewrite empty,Z.eqb_refl.
  all: destruct (Z.eqb_spec (gz_eof g) 0), (Z.eqb_spec (gz_avail_in g) 0);
    cbn [negb orb];try tauto;
    destruct (Z.eqb_spec (gz_how g) 0), (Z.ltb_spec n (2*gz_size g)), (Z.eqb_spec (gz_how g) 1);
    cbn [orb];intuition lia.
Qed.
Section Select.
Context {rc:runConstT}.
Theorem run resv D T L R m st d lb lib fk ra sp gp tp lo B p g dst got n
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms :
  let top:=bv_unsigned sp in let q:=top-240 in let off:=target g n in
  let regs:=Body.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> 0<n<=32768 -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> hand m d lib p g -> gz_mode g=GZ_READ ->
  Head.at_head R m lo p dst got n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
  evtF img R (fun last=>exists mf pad link t0 t1 t2 b1 b2 b3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr,
    last=MS (Reg.registers link (wz q) gp tp t0 t1 t2 p got n (wz n) b1 b2 b3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
       fr (pc off) fc None mf (seg_rom img) /\
    (off=408 -> b1=wz (gz_have g)) /\ (off=744 \/ off=784 -> b2=wz n) /\
    Body.grd_midA mf R top lo (GzipReadHaveStartAU.saved p pad (wz n) regs) /\
    (forall X,F.post D sp tp L R lb lib fk X lo m st d mf lib fc B R) /\
    F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp /\ hand mf d lib p g /\
    munch [(q+132,q+136)] m mf /\ wmono img m mf) ms.
Proof.
  intros top q off regs depth width parent pinned held mode
    (pad & old & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr & -> &
     (slots & stack & valid & geo & cover) & block & footprint & floor).
  fold top q in slots,stack,geo,cover. fold regs in slots.
  change (rw_cells img m q (GzipReadHaveStartAU.saved p pad old regs)) in slots.
  destruct (GzipBulkReadFieldsAU.dispatch m _ p g (proj1 (proj1 held)) (proj1 ((proj1 (proj2 (proj1 held))) mode)))
    as (have & eof & avail & how & size & hv & ef & ai & sz & modes).
  assert (locals:Reg.locals q p m).
  { pose proof (GzqRepCellsP.rw_cells_slice img m q _ 0 16 slots) as first.
    change (rw_cells img m (q+0) (Reg.fixed p)) in first;now rewrite Z.add_0_r in first. }
  eapply evtF_mono.
  - eapply (Dispatch.run p (gz_have g) (gz_eof g) (gz_avail_in g) (gz_how g) (gz_size g) got n top lo old R m);
      first [assumption|exact (GzipReadHaveStartAU.amount _ _ _ _ _ _ slots)].
  - intros last (mf & b1 & b2 & b3 & -> & transfer & direct & fx & amount & changes & mono & valid1 & stack1).
    assert (spill:rw_cells img mf q (GzipReadHaveStartAU.saved p pad (wz n) regs))
      by exact (GzipReadHaveStartAU.store _ _ _ _ _ _ _ _ slots changes mono amount).
    assert (stack_changes:munch [(lo,top)] m mf).
    { eapply munch_weaken;[|exact changes]. intros a outer;pose proof (proj1 geo);unfold q;cbn [outside] in *;intuition lia. }
    destruct (GzipBulkReadStackAU.run resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g depth parent pinned held
      stack_changes mono valid1) as (post & frame & pin1 & hand1).
    exists mf,pad,link,t0,t1,t2,b1,b2,b3,a4,a5,a6,a7,temp,t3,t4,t5,t6,fr.
    split;[reflexivity|]. split;[exact transfer|]. split;[exact direct|]. split;[exact (conj spill (conj stack1 (conj valid1 (conj geo cover))))|].
    exact (conj post (conj frame (conj pin1 (conj hand1 (conj changes mono))))).
Qed.
End Select.
