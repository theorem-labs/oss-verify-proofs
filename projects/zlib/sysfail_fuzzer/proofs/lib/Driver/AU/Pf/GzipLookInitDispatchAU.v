(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun ZHooksS GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzReadSAUW2
  GzMallocCalleeSAU GzWriteSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU LookBufferFlowAU LookFieldMemoryAU
  LookExistingAU GzLookWalkPfAU GzipLookInitBuffersAU GzipLookInitLiftAU GzipLookInitReadAU
  GzipLookInitResumeAU GzipLookInitWritesAU GzipLookInitSuccessAU GzipLookInitCellsAU GzipLookInitGrowthAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module Flow:=LookBufferFlowAU. Module Walk:=GzLookWalkPfAU.
Module Bank:=GzipLookInitBuffersAU. Module M:=GzMallocCalleeSAU. Module W:=GzReadSAUW2.
Module Lift:=GzipLookInitLiftAU. Module Cells:=GzipLookInitCellsAU. Module Read:=GzipLookInitReadAU.
Module Resume:=GzipLookInitResumeAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation k:=Bank.frame_size.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Definition release:=wz (AddrAUS.f_gz_look+676+20).

Theorem call {rc:runConstT} resv D T L R R1 R2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk lo B
  ra sp tp gp kept fr fc caller f1 m m1 mx m2 m3 before p g i o bi fi bo fo saved :
  let top:=bv_unsigned sp in let q:=top-k in let child:=wz q in let old:=tab d lib in
  k+UncompressInitStmtA.IIZ_LO_A<=D -> 2<=T -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  rep m old p g -> gz_in_heapA old g (lb++lib) -> GzReadM.gz_rhinv g -> gz_size g=0 -> W.rd_f2sA g d ->
  M.malloc_resA (gz_want g) d lib (Some (bi,fi)) i d1 lib1 m1 ->
  F.post D sp tp L R lb lib fk (fun _=>False) lo m st1 d1 m1 lib1 f1 B R1 ->
  munch [(p+48,p+56)] m1 mx -> wmono img m1 mx ->
  M.malloc_resA (2*gz_want g) d1 lib1 (Some (bo,fo)) o d2 lib2 m2 ->
  F.post OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK child tp L R1 lb lib1 fk (fun _=>False) lo mx st2 d2 m2 lib2 fc B R2 ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m st2 d2 m3 lib2 fc B R2 ->
  F.pre resv D 2 L R2 m3 st2 d2 lb lib2 fk caller sp tp fc lo B ->
  Walk.glk_st_preAU p m3 R2 top lo saved -> Z.of_nat (cells_size saved)=k ->
  rw_cells img m2 (p+48) [C8 (wz i)] -> Flow.destination true p g i o sp gp tp kept fr fc m2 before m3 ->
  impl R2 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD G0 (fun hk=>Lift.model ZHooksS.zgS (ZHooksS.gh_z hk)) d2) st2
    (fun r sf Rf last=>let '(os,zr):=fst r in let done:=snd r in
      exists mf fresh ff fc' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
        Walk.glk_st_preAU p mf Rf top lo saved /\
        F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m sf done mf (fresh++lib2) fc' B Rf /\
        d_alloc_n d2<=d_alloc_n done<=d_alloc_n d2+1 /\ d_sched32 done=d_sched32 d2 /\ d_cfg done=d_cfg d2 /\
        DslZlibS.zt_sys (d_t done)=DslZlibS.zt_sys (d_t d2) /\
        match os with
        | Some ist => let h:=Cells.state g bi fi bo fo (GzInf (ZIface.zr_strm zr) ist) in
          last=LookExistingAU.dispatch h p gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 (wz (p+56)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) t3 t4 t5 t6 ff fc' mf top /\
          hand mf done (fresh++lib2) p h /\ GzReadM.gz_rinv h /\ GzReadRun.gz_rdW h /\ W.rd_f2sA h done /\
          (forall id obj,old id=Some obj -> tab done (fresh++lib2) id=Some obj) /\ GzipDecompGrowth.grew d done g h
        | None => last=Walk.glk_msAU AddrAUS.f___interceptor_trampoline_free p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44))
             kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) release gp tp t0 t1 t2 (wz o) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ff fc' mf top /\
          fresh=[] /\ d_blocks done=d_blocks d2 /\ W.rd_f2sA g done /\ rw_cells img mf (p+48) [C8 (wz i)] /\ rw_cells img mf (p+56) [C8 (wz o)] /\
          rw_cells img mf (p+40) [C4 (wz (gz_want g))] /\ rw_cells img mf (p+136) [C8 (wz 0)] /\ rw_cells img mf (p+144) [C4 (wz 0)] /\
          DrvAgree.magree img (Cells.kept p) m mf /\
          (forall id obj,In id (GzStateBlkA.gz_ownedA g) -> old id=Some obj ->
             DrvAgree.magree img (fun a=>ab3_addr obj<=a<ab3_addr obj+ab3_size obj) m mf) /\ wr_at img mf (p+136) 112
        end) before.
Proof.
  intros top q child old depth enough pre physical own rh zero file mi post1 stores mono mo post2 total ready frame width input dst.
  pose proof physical as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    ([[pid base] extent] & hit & addr & cap) & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
  change (base=p) in addr;subst base;change (248<=extent) in cap.
  pose proof (bmapA_In _ _ _ _ hit) as member.
  pose proof mi as (_ & efi & _ & _ & ki & _ & l1 & _ & _ & ds1 & _).
  pose proof mo as (_ & _ & _ & _ & ko & _ & l2 & _ & _ & ds2 & _).
  assert (listed:In (pid,p,extent) lib2) by (rewrite l2,l1;right;right;exact member).
  assert (file2:W.rd_f2sA g d2) by (rewrite ds2,ds1;exact file).
  assert (low:0<UncompressInitStmtA.IIZ_LO_A) by (apply Z.ltb_lt;reflexivity).
  pose proof (Bank.call resv D L R2 m3 st2 d2 lb lib2 fk caller sp gp tp fr fc lo B pid p extent g i o kept saved m2 before
     depth ready (proj1 (proj2 file2)) listed cap frame dst) as init.
  pose proof (Read.observe resv R2 d2 st2 before _ g bi fi bo fo rh zero ltac:(rewrite efi;intros;unfold G0;lia) file2 init) as observed.
  unfold impl in observed |- *. eapply SysStepF.implF_epost_evtF;[exact observed|].
  intros [[[os zr] done] sf] Rf last [native (system & _ & read)].
  destruct native as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ff & fc' & mf & nb & fresh & machine &
    inner & added & pairs & ranges & _ & ticks & schedule & cfg & wr & codes & outcome).
  rewrite machine.
  destruct (Resume.frame resv D 2 L R2 Rf m3 st2 d2 lb lib2 fk caller sp tp fc lo B sf done mf fresh fc' (pid,p,extent) p saved
    ltac:(lia) ready listed eq_refl cap width frame inner) as (restored & effect).
  assert (completed:F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m sf done mf (fresh++lib2) fc' B Rf).
  { eapply LookFieldMemoryAU.combine;[exact total|exact effect|intros a [oldwrite|newwrite];[exact oldwrite|unfold Resume.writes in newwrite;lia]]. }
  destruct os as [ist|].
  - destruct read as (ri & rd & file'). destruct outcome as (_ & code & perm & stream & _).
    destruct (GzipLookInitSuccessAU.returned resv D T L R R1 R2 Rf st st1 st2 sf d d1 d2 done lb lib lib1 lib2 fresh fk lo B
      ra sp tp gp kept fr fc f1 fc fc' m m1 mx m2 m3 mf before p g i o bi fi bo fo (ZIface.zr_strm zr) ist nb
      ltac:(lia) pre physical own rh zero mi post1 stores mono mo post2 input dst inner added pairs perm wr stream)
      as (newrep & newown & grow).
    rewrite code;cbn [ZIface.Z_OK].
    eapply evtF_mono;[eapply Resume.dispatch;[exact restored|exact newrep|exact (proj1 ri)]|].
    intros last' ->. exists mf,fresh,ff,fc',t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6.
    split;[exact restored|]. split;[exact completed|]. split;[exact ticks|]. split;[exact schedule|]. split;[exact cfg|]. split;[exact system|].
    split;[reflexivity|]. split;[eapply Read.handle;[exact newrep|exact newown|exact ri|exact rd]|].
    split;[exact ri|]. split;[exact rd|]. split;[exact file'|]. split;[exact grow|].
    pose proof pre as [_ (_ & _ & _ & _ & _ & _ & _ & n0 & limit & _)].
    eapply GzipLookInitGrowthAU.estate;[assumption|lia|exact mi|exact mo|exact added|exact (proj1 (proj2 (proj2 inner)))|intros id found;exact (proj1 (ranges id found))|exact perm|exact rh|exact zero].
  - destruct outcome as (bad & none & nofresh).
    pose proof pre as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _) _].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in page.
    assert (floor:ATOP<=q-2224) by (unfold q,top;lia).
    assert (grows:forall b,In b lib -> In b lib1 /\ In b lib2) by (intros b inside;rewrite l2,l1;cbn;tauto).
    destruct (GzipLookInitWritesAU.handle resv D T L R R1 R2 Rf st st1 st2 sf d d1 d2 done lb lib lib1 lib2 (fresh++lib2) fk lo B
      ra sp tp gp kept fr fc f1 fc fc' m m1 mx m2 m3 mf before p g i o (pid,p,extent) pre floor member eq_refl cap grows apart post1 stores mono
      post2 input dst inner) as (same & keep & want & ci & co & next & empty).
    pose proof restored as (block & (_ & _ & _ & _ & foot) & _ & cover).
    eapply evtF_mono;[eapply Walk.gz_look_init_ret_fail_walkAU;first [exact (conj block (conj foot cover))|exact co|exact bad|exact codes|exact (wz o)]|].
    intros released ->. exists mf,fresh,ff,fc',t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6.
    split;[exact restored|]. split;[exact completed|]. split;[exact ticks|]. split;[exact schedule|]. split;[exact cfg|]. split;[exact system|].
    split;[reflexivity|]. split;[exact nofresh|]. split;[now rewrite none in added|exact (conj read (conj ci (conj co (conj want (conj next (conj empty (conj same (conj keep wr))))))))].
Qed.
