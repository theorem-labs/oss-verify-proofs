(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzReadUiPf DslZlibS
  SysState ZHooksS ZHookAgreeS GzipLiftReturn GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require GzIinit2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSExitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzRepsCAU GzWriteSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitLiftAU GzipLookInitCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module Lift:=GzipLookInitLiftAU. Module Cells:=GzipLookInitCellsAU. Module W:=GzReadSAUW2.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation run:=(fun hk=>Lift.model ZHooksS.zgS (ZHooksS.gh_z hk)).
Local Notation tab d lib:=(LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD G0).

Theorem observe R d st ms Q g bi fi bo fo :
  GzReadM.gz_rhinv g -> gz_size g=0 -> (forall x,0<=fi x<256) -> W.rd_f2sA g d ->
  impl R (lift run d) st Q ms ->
  impl R (lift run d) st
    (fun r ps Rx final=>Q r ps Rx final /\
      DslZlibS.zt_sys (d_t (snd r))=DslZlibS.zt_sys (d_t d) /\
      DslZlibS.zt_errno (d_t (snd r))=(if Lift.denied d then DslZlibS.ENOMEM else DslZlibS.zt_errno (d_t d)) /\
      let '(ost,zr):=fst r in match ost with
      | Some ist => let h:=Cells.state g bi fi bo fo (GzInf (ZIface.zr_strm zr) ist) in
          GzReadM.gz_rinv h /\ GzReadRun.gz_rdW h /\ W.rd_f2sA h (snd r)
      | None => W.rd_f2sA g (snd r)
      end) ms.
Proof.
  intros read zero bytes (file & wf & erange) native.
  destruct (GzLookAllocU.tot_init2 (ZIface.mkZCall [] 0 ZIface.zstrm0) 31 (ZHooksS.gs0 d) wf)
    as (ans & [tick sched cfg sy err log] & oracle & eqs & eqc & newwf).
  change (sched=d_sched32 d) in eqs;change (cfg=d_cfg d) in eqc;subst sched cfg.
  pose proof (GzReadRunPf.init_facts_31 GzReadUiPf.gz_init2_ui G0 (ZHooksS.gs0 d) ans _ oracle) as inv.
  destruct (ZHookAgreeS.zhook_agree _ _ Lift.model (GzIinit2U.iinit2_uniform _ _) G0 d ans _ oracle)
    as (inner & ran & _ & _ & oldsys & olderr).
  change (sy=DslZlibS.zt_sys (d_t d)) in oldsys.
  change (err=(if ZHooksS.has_deny (zg_log inner) then DslZlibS.ENOMEM else DslZlibS.zt_errno (d_t d))) in olderr.
  rewrite (Lift.log _ _ _ ran) in olderr.
  pose proof (ZliftSExitA.zliftS_exit_errnoF psegsAUS _ _ (ModelA.amallocD resv) ModelA.afreeD R _ G0 run d ans _ st Q ms oracle native) as returned.
  pose proof (GzipLiftReturn.returned psegsAUS _ _ (ModelA.amallocD resv) ModelA.afreeD R G0 run d ans tick sy err log st _ ms oracle returned) as precise.
  eapply ImplAKit.implMDA_mono;[exact precise|].
  intros [[ost zr] dx] ps Rx final [(post & eq & _) exact_ghost].
  change ((ost,zr)=ans) in eq;subst ans.
  change (ZHooksS.gs0 dx=ZHooksS.mkGS tick (d_sched32 d) (d_cfg d) sy err []) in exact_ghost.
  injection exact_ghost as _ _ _ system errno. cbn [fst snd].
  split;[exact post|]. split;[congruence|]. split;[congruence|].
  assert (current:W.rd_f2sA g dx).
  { unfold W.rd_f2sA,W.rd_f2A in *;rewrite system,oldsys,errno,olderr.
    split;[exact file|]. split;[exact wf|]. destruct (Lift.denied d);[unfold DslZlibS.ENOMEM;lia|exact erange]. }
  destruct ost as [ist|];[|exact current].
  destruct inv as (cars & bounded & counters & queue & ui).
  destruct (GzReadRunPf.alloc_ok_inv g bi fi bo fo (ZIface.zr_strm zr) ist read zero bytes cars bounded counters queue ui)
    as [rh rd]. pose proof read as (_ & _ & _ & positive & cover & _).
  assert (empty:gz_have g=0).
  { destruct (Z_lt_ge_dec 0 (gz_have g)) as [some|];[destruct (cover some)|];lia. }
  set (h:=Cells.state g bi fi bo fo (GzInf (ZIface.zr_strm zr) ist)).
  change (GzReadM.gz_rhinv h) in rh. change (GzReadRun.gz_rdW h) in rd.
  split;[split;[exact rh|change (gz_have g=0);exact empty]|]. split;[exact rd|].
  unfold W.rd_f2sA,W.rd_f2A in current |- *. change (gz_fd h) with (gz_fd g). exact current.
Qed.

Lemma handle d lib p m g bi fi bo fo z ist :
  let h:=Cells.state g bi fi bo fo (GzInf z ist) in
  rep m (tab d lib) p h -> GzStateBlkA.gz_in_heapA (tab d lib) h lib ->
  GzReadM.gz_rinv h -> GzReadRun.gz_rdW h -> hand m d lib p h.
Proof.
  intros h physical owned [rh _] (wb & wq & ui).
  split;[|exact owned]. split;[exact physical|]. split.
  - intros _. exact (conj rh (conj wq (conj ui (conj wb (fun _=>eq_refl))))).
  - intros writer. pose proof (proj1 rh) as reader;rewrite writer in reader.
    unfold GZ_WRITE,GZ_READ in reader;lia.
Qed.
End Read.
