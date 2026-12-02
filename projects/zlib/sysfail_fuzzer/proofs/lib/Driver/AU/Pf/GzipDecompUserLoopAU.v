(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompUserPreserveAU GzipDecompStaticOutputAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step Frame MState Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun GzReadRunPf GzStateBlkA
  GzipDecompLoopModel GzipDecompDiagnosticModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzOpenS GzStateP GzDcL0 GzDcL GzDcL2 GzDcV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompUserLoopStateAU GzipDecompUserRefillInflateAU GzipDecompReportAU
    GzipDecompDataAU GzipDecompOrdinaryAU GzipRuntimePinAU GzipDecompUserHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module Chain:=GzipDecompUserLoopStateAU. Module C:=GzCallInstSAU.
Module Positive:=GzipDecompUserRefillInflateAU. Module Again:=Positive.Continue. Module Turn:=Again.Turn.
Module Call:=Turn.Call. Module Walk:=Call.Walk. Module N:=Call.Steps.N. Module Iter:=Positive.Iter.
Module ErrorR:=GzipDecompReportAU. Module Err:=ErrorR.Error. Module Data:=GzipDecompDataAU.
Module Plain:=GzipDecompLoopModel. Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Junk:=Chain.Junk. Module CellsKeep:=GzipDecompUserHandleAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation member d lib g:=(GzStateBlkA.gz_in_heapA (tab d lib) g lib).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation nbytes xs:=(Z.of_nat (length xs)).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation tgt:=GzReadM.GzToUser.

Section Execute.
Context {rc:runConstT} (resv:list (Z*Z)) (D T0:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock)
  (top lo B p dest cap:Z) (tp gp ra:word) (R0:footprint) (m0:word->option byte) (st0:ModelA.PStateA)
  (d0:DS) (lib0:list block) (g0:gzst) (fc0:bv 32) (bo:N) (oo:list Z) 
  (junk:list byte) (link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11:word).
Local Notation sp:=(wz (top-160)).
Local Notation saved:=(Walk.gdc_spillAU junk p++Walk.gdc_savedAU v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 link).
Local Notation chain:=(Chain.chain D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation terminal v acc g:=(fun _:ZHooksS.gzhooks ZHooksS.zgS=>GzDcL0.dtail tgt (v,acc,g)).
Hypothesis initial:pre resv D T0 L R0 m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B.
Hypothesis deep:0<D.
Hypothesis initial_handle:hand m0 d0 lib0 p g0.
Hypothesis pinned:pin m0 tp.
Hypothesis fixed:GzipDecompStaticOutputAU.inside dest cap.
Hypothesis geo:N.nrl_geoA 160 top lo.
Hypothesis ceiling:top<=Base.al_top L.
Hypothesis pointer:0<p<2^64.
Hypothesis cap32:0<cap<2^31.

Definition resources R m st d lib fc g acc :=
  chain R m st d lib fc g /\ rep m (tab d lib) p g /\ member d lib g /\
  gz_have g=0 /\ gz_how g<>COPY /\ gz_out g=Some (bo,oo) /\ 0<gz_size g /\
  rw_cells img m (top-160) saved /\ N.nrl_fpA R 160 top /\
  rw_cells img m dest [CB (length acc) (Stdio.to_bytes acc)] /\
  rw_cells img m (p+160) [C8 (wz (dest+nbytes acc))] /\ rw_cells img m (p+168) [C4 (wz (cap-nbytes acc))].

Lemma at_link R m st d lib fc g T site : chain R m st d lib fc g -> bv_unsigned site mod 2=0 ->
  DState.d_alloc_n d+T<2^31 -> pre resv D T L R m st d lb lib fk site sp tp fc lo B /\ pin m tp.
Proof.
  intros trace even budget. exact (Chain.pre_at D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 ra resv T0 st0 fc0 initial
      deep R m st d lib fc g T site trace initial_handle pinned fixed even budget).
Qed.

Lemma both (d:DS) lib g : member d lib g -> GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib).
Proof.
  intros (ids & members & apart);split;[exact ids|]. split;[|exact apart].
  intros id own;destruct (members id own) as (k & lookup & present);exists k;split;[exact lookup|apply in_or_app;now right].
Qed.

Lemma after_read T R m st d lib fc g acc link0 code h sx dx Rx mx libx fcx :
  resources R m st d lib fc g acc -> pre resv D T L R m st d lb lib fk link0 sp tp fc lo B ->
  nbytes acc<=cap -> GzReadM.gz_rhinv g -> Turn.current d dx g h ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
  Call.carried resv D L R m d lb lib fk tp top lo B p g saved code h sx dx Rx mx libx fcx ->
  resources Rx mx sx dx libx fcx h acc.
Proof.
  intros (trace & physical & owned & empty & how & out & sz & frame & cover & bytes & cursor & room)
    entry limit rh current sched cfg fetched.
  pose proof current as (fresh & kept & members & count & _ & _ & _ & _ & self & (size & _ & same & have) & mode).
  pose proof fetched as (effects & lists & all_owned & hand1 & maps & _ & _ & saved1 & cover1 & _).
  pose proof (Err.restrict_to_lib dx libx h lb all_owned) as owned1.
  pose proof (proj1 (proj2 entry)) as thread.
  pose proof (proj1 (proj1 entry)) as hp.
  pose proof (GzipDecompUserPreserveAU.across D sp tp L R lb lib fk _ lo m d st sx dx mx libx fcx B Rx p g dest cap
       thread hp physical (both _ _ _ owned) fixed (fun a hit=>hit) effects) as area.
  pose proof (proj2 (GzipDecompUserPreserveAU.prefix dest cap m mx acc area (conj limit bytes))) as bytes1.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 fetched)))))) as cur_kept.
  assert (cursor1:rw_cells img mx (p+160) [C8 (wz (dest+nbytes acc))]) by
     (eapply (CellsKeep.cells_eq_onYA m mx _ _ cursor);intros a band;apply cur_kept;cbn in band;lia).
  assert (room1:rw_cells img mx (p+168) [C4 (wz (cap-nbytes acc))]) by
     (eapply (CellsKeep.cells_eq_onYA m mx _ _ room);intros a band;apply cur_kept;cbn in band;lia).
  split.
  - eapply (Chain.refill D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 ra resv T0 st0 fc0 initial deep
      R m st d lib fc g Rx mx sx dx libx fcx h link0 T);try assumption;lia.
  - split;[exact (proj1 (proj1 hand1))|]. split;[exact owned1|]. split;[congruence|]. split;[congruence|].
    split;[congruence|]. split;[lia|]. exact (conj saved1 (conj cover1 (conj bytes1 (conj cursor1 room1)))).
Qed.

Variable Q:(Z*list Z*gzst)*DS->ModelA.PStateA->footprint->machine_state->Prop.
Definition finish := forall R m st d lib fc g acc v last ret t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
   resources R m st d lib fc g acc -> GzReadRunPf.dinv g -> nbytes acc<=cap -> gz_s32 v ->
   impl R (lift (terminal v acc g) d) st Q
      (Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+668) p cap (wz v) last ret gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 fr fc m top).
Hypothesis close:finish.

Lemma diagnostic (keep:bool) site R m st d lib fc g acc v mid prev h gs dx sx Rx ms :
  resources R m st d lib fc g acc -> GzReadM.gz_rhinv g -> nbytes acc<=cap -> gz_s32 v ->
  (if keep then mid else prev)=wz v ->
  Err.returned keep site D L R m d lb lib fk gp tp top lo B p g cap mid prev saved h gs (h,dx) sx Rx ms ->
  impl Rx (lift (terminal v acc h) dx) sx Q ms.
Proof.
  intros (trace & physical & owned & empty & how & out & sz & _ & _ & bytes & ptr & room) rh limit signed status
   (_ & sched & cfg & _ & _ & _ & invariant & rdw & history & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & fcx & mx & libx & -> & call & bk & lk & physical1 & owned1 & _ & saved1 & cover1 & cursors & buffer).
  pose proof (Chain.diagnostic D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 ra resv T0 st0 fc0 initial deep
    R m st d lib fc g Rx mx sx dx libx fcx h trace owned call bk lk history sched cfg) as trace1.
  destruct history as (_ & _ & (err & message & shape) & _).
  pose proof (proj1 (proj2 initial)) as thread.
  pose proof (Chain.effects D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 R m st d lib fc g trace)
     as [(_ & _ & _ & _ & hp & _) _].
  pose proof (GzipDecompUserPreserveAU.across D sp tp L R lb lib fk _ lo m d st sx dx mx libx fcx B Rx p g dest cap
     thread hp physical (both _ _ _ owned) fixed (fun a hit=>Err.E.Frame.w0_errx_fpA _ p g a (proj1 owned) hit) call) as area.
  rewrite status. eapply close;[| |exact limit|exact signed].
  - split;[exact trace1|]. split;[exact physical1|]. split;[exact owned1|]. rewrite shape.
    split;[exact empty|]. split;[exact how|]. split;[exact out|]. split;[exact sz|].
    split;[exact saved1|]. split;[exact cover1|]. split;[|split].
    + exact (proj2 (GzipDecompUserPreserveAU.prefix dest cap m mx acc area (conj limit bytes))).
    + eapply (CellsKeep.cells_eq_onYA m mx _ _ ptr). intros a band;apply cursors;cbn in band;lia.
    + eapply (CellsKeep.cells_eq_onYA m mx _ _ room). intros a band;apply cursors;cbn in band;lia.
  - split;[exact invariant|]. split;[rewrite shape;change (0<gz_size g);lia|exact rdw].
Qed.



Definition head f g d had previous acc := had=cap ->
  forall R m st lib fc mid ret t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  resources R m st d lib fc g acc ->
  impl R (lift (GzDcL.dprog tgt f cap previous acc g) d) st Q
    (Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+192) p cap mid (wz previous) ret gp tp t0 t1 t2
       a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).

Hypothesis error_depth:GzStackDepthsSA.GZERROR_STACK_SA<=D.
Lemma dispatch TB f R m st d lib fc g acc mid ans dx sx Rx ms :
  let rv:=GzDcL0.drc ans in let h:=GzDcL0.dg2 acc g ans in let next:=GzDcL0.dacc acc ans in let room:=cap-nbytes next in
  (forall g' d' had v bytes,Plain.ready TB f g' d' had v bytes -> head f g' d' had v bytes) ->
  resources R m st d lib fc g acc -> DState.d_alloc_n dx+GzOpenS.GZERROR_TICKS<2^31 ->
  GzReadRunPf.dinv (GzDcL0.dg2c g ans) ->
  (rv<>ZIface.Z_STREAM_ERROR -> rv<>ZIface.Z_NEED_DICT -> rv<>ZIface.Z_MEM_ERROR -> rv<>ZIface.Z_DATA_ERROR ->
     room<>0 -> rv<>ZIface.Z_STREAM_END -> Plain.ready TB f h dx cap rv next) ->
  Iter.Advance.dispatch_post L R d lb lib fk m gp tp mid top p lo B dest cap g junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
     D dx sx Rx h next room rv ms ->
  impl Rx (lift (fun hk=>ZIface.sbind (GzDcL0.dafter hk f cap acc g ans) (GzDcL0.dtail tgt)) dx) sx Q ms.
Proof.
  intros rv h next room recur before budget core more
   (libx & u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & fr & fcx & mx & at_pc & effects &
    listkeep & mapkeep & tick & cfg & sched & system & phys & owned & stack & bytes & cursor & size & limits & signed & cover & growth).
  destruct before as (old & _ & _ & empty0 & how0 & out0 & cap0 & _).
  pose proof (Chain.inflate D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 ra resv T0 st0 fc0 initial deep
     R m st d lib fc g Rx mx sx dx libx fcx h old effects listkeep growth (proj1 tick) sched cfg) as trace.
  assert (reading:GzReadRunPf.dinv h) by (apply GzipDecompDiagnosticModel.handle;exact core).
  assert (geometry:gz_have h=0 /\ gz_how h<>COPY /\ gz_out h=Some (bo,oo) /\ 0<gz_size h).
  { unfold h;rewrite GzDcL0.dg2_eq;destruct (0<?nbytes (GzDcL0.dacc acc ans));exact (conj empty0 (conj how0 (conj out0 cap0))). }
  destruct geometry as (empty & how & out & capacity).
  assert (state:resources Rx mx sx dx libx fcx h next).
  { unfold resources. do 11 (split;[assumption|]). exact size. }
  pose proof (both _ _ _ owned) as all_live. pose proof (proj1 (proj1 reading)) as rh.
  pose proof effects as [(_ & _ & _ & _ & heap & _ & _ & sys & _) _].
  assert (wf:SysState.sys_wf (DslZlibS.zt_sys (DState.d_t dx))) by (eapply SysCellsP.sys_cells_wf;exact sys).
  assert (len:nbytes next<=cap) by (unfold room in *;lia).
  assert (sized:Z.of_nat (cells_size saved)=160) by reflexivity.
  subst ms.
  destruct (Z.eq_dec rv ZIface.Z_DATA_ERROR) as [data|nodata].
  - destruct (Z.eq_dec (gz_junk h) 1) as [junked|active].
    + destruct (at_link _ _ _ _ _ _ _ 1 (Err.link 624) trace eq_refl budget) as [entry _].
      eapply (Data.trailing resv L Rx mx sx dx lb libx fk p cap top lo B gp tp fr fcx
        (wz (AddrAUS.f_gz_decomp+252)) mid u0 u1 u2 (wz room) a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6
        junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 tgt f acc g ans D 1 Q);
        first [eassumption|idtac].
      intros final x y saved1 phys1 writes mono valid stack1.
      pose proof phys as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          self & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
      assert (img:AddrAUS.d_sc_io+32769<=AddrAUS.img_hi) by (vm_compute;discriminate).
      pose proof self as (obj & mapped & addr & extent).
      pose proof (GzipDecompApartAU.above_image L Rx _ lb libx fk mx heap obj (LibBlkMapA.bmapA_In _ _ _ _ mapped)) as hi.
      assert (spvalue:bv_unsigned sp=top-160) by (apply wa_unsigned;unfold N.nrl_geoA,HIGHMEM_LO in geo;lia).
      pose proof (Chain.trailing D L lb fk lo B p dest cap sp tp R0 m0 d0 lib0 g0 ra resv T0 st0 fc0 initial deep
          Rx mx sx dx libx fcx h final trace self writes mono valid ltac:(now rewrite spvalue)) as trace1.
      eapply close;[| |exact len|change (-2^31<=0<2^31);lia].
      * split;[exact trace1|]. split;[exact phys1|]. split;[exact owned|]. split;[exact empty|].
        split;[change (LOOK<>COPY);discriminate|]. split;[exact out|]. split;[exact capacity|].
        split;[exact saved1|]. split;[exact cover|]. split;[|split].
        -- eapply rw_cells_transport;[exact bytes|exact writes|exact mono|].
           unfold Junk.changes;cbn [disjoint_from fst snd cells_size csize].
           assert (outside:dest+nbytes next<=p \/ p+248<=dest) by (unfold GzipDecompStaticOutputAU.inside in fixed;left;lia).
           fold next;rewrite Nat.add_0_r;clear -outside;destruct outside;repeat split;first [left;lia|right;lia].
        -- eapply rw_cells_transport;[exact cursor|exact writes|exact mono|].
           clear;unfold Junk.changes;cbn [disjoint_from fst snd cells_size csize];repeat split;first [left;lia|right;lia].
        -- eapply rw_cells_transport;[exact size|exact writes|exact mono|].
           clear;unfold Junk.changes;cbn [disjoint_from fst snd cells_size csize];repeat split;first [left;lia|right;lia].
      * destruct reading as ((rh1 & msg1) & positive & rdw1).
        exact (conj (conj (GzDcV.rhinv_junkpath _ rh1) msg1) (conj positive rdw1)).
    + destruct (at_link _ _ _ _ _ _ _ GzOpenS.GZERROR_TICKS (Err.link 624) trace eq_refl budget) as [entry flag].
      eapply (Data.run resv L Rx mx sx dx lb libx fk p cap top lo B gp tp fr fcx
        (wz (AddrAUS.f_gz_decomp+252)) mid u0 u1 u2 (wz room) a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6
        junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 tgt f acc g ans D Q);try assumption.
      intros final gs dy sy Ry ms report.
      eapply (diagnostic true 624 Rx mx sx dx libx fcx h next rv (wz rv) (wz rv) final gs dy sy Ry ms);
        first [reflexivity|eassumption].
  - destruct (Z.eq_dec rv ZIface.Z_STREAM_ERROR) as [stream|ok1];
    [assert (reported:ErrorR.reports rv) by now left|destruct (Z.eq_dec rv ZIface.Z_NEED_DICT) as [dict|ok2];
      [assert (reported:ErrorR.reports rv) by (right;now left)|destruct (Z.eq_dec rv ZIface.Z_MEM_ERROR) as [memory|ok3];
        [assert (reported:ErrorR.reports rv) by (right;now right)|]]].
    1-3:assert (even:bv_unsigned (Err.link (ErrorR.site rv)) mod 2=0)
        by (unfold ErrorR.site;destruct (ErrorR.memory rv);reflexivity);
        destruct (at_link _ _ _ _ _ _ _ GzOpenS.GZERROR_TICKS _ trace even budget) as [entry flag];
        eapply (ErrorR.run resv L Rx mx sx dx lb libx fk p cap top lo B gp tp fr fcx saved
          (wz (AddrAUS.f_gz_decomp+252)) mid u0 u1 u2 (wz room) a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6
          tgt f acc g ans D Q);try assumption.
    1-3:intros final gs dy sy Ry ms report;
      eapply (diagnostic (ErrorR.memory rv) (ErrorR.site rv) Rx mx sx dx libx fcx h next rv
          (ErrorR.status rv mid) (wz rv) final gs dy sy Ry ms);try assumption;
      unfold ErrorR.status;destruct (ErrorR.memory rv);reflexivity.
    destruct (GzipLookReturnedAU.fields L Rx mx _ _ lb libx fk p h heap phys rh) as (block1 & footprint1 & _).
    eapply (GzipDecompOrdinaryAU.dispatch resv Rx dx sx mid (wz (AddrAUS.f_gz_decomp+252))
     gp tp u0 u1 u2 a1 a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 fr fcx mx p cap top Q tgt f acc g ans);try assumption.
    + intros _ x y;eapply close;[exact state|exact reading|exact len|exact signed].
    + intros positive pending y. change (0<room) in positive.
      exact (recur h dx cap rv next (more ok1 ok2 ok3 nodata ltac:(lia) pending) eq_refl
        Rx mx sx libx fcx (wz 1) (wz (AddrAUS.f_gz_decomp+252))
        u0 u1 u2 (wz room) y a2 a3 a4 a5 a6 a7 u3 u4 u5 u6 fr state).
Qed.


Hypothesis inflate_stack:Iter.Native.INFZ_STACK_A<=D.
Hypothesis read_stack:208+GzStackDepthsSA.GZERROR_STACK_SA<=D.
Hypothesis singleton:In [Base.AMALLOC_PC] (Base.al_U L).
Hypothesis window:In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L).
Hypothesis free:Iter.Pending.Occupancy.sm_free L fk 0.

Theorem run TB f g d had previous acc : Plain.ready TB f g d had previous acc -> head f g d had previous acc.
Proof.
  eapply (Plain.loop tgt TB head). clear f g d had previous acc.
  intros f recur g d had previous acc ready turn same R m st lib fc mid ret t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr state.
  subst had. pose proof state as (trace & physical & owned & empty & how & out & capeq & saved0 & cover & bytes & cursor & room).
  pose proof ready as ((measure & invariant & wf & limit & _) & bounds & high & _ & signed).
  change (0<=DState.d_alloc_n d<=TB) in bounds.
  pose proof invariant as ((rh & msg) & positive & rdw).
  pose proof (both _ _ _ owned) as all_live.
  unfold Plain.turn in turn. destruct (Z.eqb_spec (gz_avail_in g) 0) as [no_input|pending].
  - destruct (at_link _ _ _ _ _ _ _ GzReadP.GZAVAIL_TICKS_S Call.Steps.link trace eq_refl ltac:(change (DState.d_alloc_n d+1<2^31);lia))
      as [entry pinned_here].
    eapply (Turn.run resv tgt TB f D L R m st d lb lib fk ret gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
      top lo B p g cap mid previous acc saved Q);first [assumption|reflexivity|exact (conj rh empty)|idtac].
    + intros code h gs dx sx Rx ms v called current stopped range.
      destruct (Again.stopped resv D L R m d lb lib fk gp tp top lo B p g cap mid previous saved code h gs dx sx Rx ms v called stopped)
        as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fres & fcx & mx & lx & -> & carry).
      pose proof called as (_ & sched & cfg & _).
      pose proof (after_read GzReadP.GZAVAIL_TICKS_S R m st d lib fc g acc Call.Steps.link code h sx dx Rx mx lx fcx state entry ltac:(lia) rh current sched cfg carry) as complete.
      pose proof current as (_ & _ & _ & _ & _ & _ & rinvE1 & rdw1 & _ & (sz1 & _) & _).
      eapply close;[exact complete| |lia|exact range].
      split;[exact (conj (proj1 (proj1 rinvE1)) (proj2 rinvE1))|]. split;[rewrite sz1;exact positive|exact rdw1].
    + intros h gs dx sx Rx ms called current no_bytes no_retry.
      eapply (Again.eof resv tgt f D L R m d lb lib fk gp tp top lo B p g cap mid previous acc saved h gs dx sx Rx ms Q);
        first [assumption|reflexivity|idtac].
      intros mx libx fcx h' gs' dy sy Ry ms' carry report.
      pose proof called as (_ & sched & cfg & _).
      pose proof (after_read GzReadP.GZAVAIL_TICKS_S R m st d lib fc g acc Call.Steps.link 0 h sx dx Rx mx libx fcx state entry ltac:(lia) rh current sched cfg carry) as next_state.
      pose proof current as (_ & _ & _ & _ & _ & _ & ((rh1 & _) & _) & _).
      eapply (diagnostic false 984 Rx mx sx dx libx fcx h acc previous mid (wz previous) h' gs' dy sy Ry ms');
        first [assumption|reflexivity|lia].
    + intros h gs dx sx Rx ms called current incoming model.
      pose proof called as (_ & sched & cfg & _).
      eapply (Positive.run resv junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 tgt TB f D L R m d lb lib fk gp tp top lo B p g
        mid previous dest cap acc h gs dx sx Rx ms Q);try assumption.
      * intros mx libx fcx carry.
        pose proof (after_read GzReadP.GZAVAIL_TICKS_S R m st d lib fc g acc Call.Steps.link 0 h sx dx Rx mx libx fcx state entry ltac:(lia) rh current sched cfg carry)
          as (_ & _ & _ & _ & _ & _ & _ & _ & _ & copied & next_ptr & left).
        exact (conj copied (conj next_ptr left)).
      * intros mx libx fcx ans dy sy Ry final;cbv zeta;intros carry budget pure status more arrived.
        pose proof (after_read GzReadP.GZAVAIL_TICKS_S R m st d lib fc g acc Call.Steps.link 0 h sx dx Rx mx libx fcx state entry ltac:(lia) rh current sched cfg carry) as next_state.
        eapply (dispatch TB f Rx mx sx dx libx fcx h acc mid ans dy sy Ry final recur next_state budget pure more arrived).
  - destruct turn as [incoming model].
    destruct (at_link _ _ _ _ _ _ _ 1 (wz (AddrAUS.f_gz_decomp+252)) trace eq_refl ltac:(lia)) as [entry _].
    eapply (Iter.run resv L R d st lb lib fk m ret gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 mid (wz previous)
       t3 t4 t5 t6 fr fc top p lo B dest cap g acc junk link v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 true tgt TB f previous D 1 Q);
      first [assumption|exact (conj rh empty)|lia|idtac].
    intros ans dx sx Rx ms;cbv zeta;intros budget pure status more arrived.
    exact (dispatch TB f R m st d lib fc g acc mid ans dx sx Rx ms recur state budget pure more arrived).
Qed.

End Execute.
