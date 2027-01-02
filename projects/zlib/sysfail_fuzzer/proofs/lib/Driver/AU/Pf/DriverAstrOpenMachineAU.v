(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require OpenCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenFrameAU DriverAstrRepAU GzipOpenMachineAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_RK.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Arr FP Walk Cells Frame Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzPathS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzRepsCAU GzOpenSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenDriverAU GzipOpenEffectsAU
  GzipOpenLengthAU GzipOpenStringAU MessageStringAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Section Machine.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Context (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA lbl:list (AsanCtrl.aptr*Z*Z)) (err:word)
  (mode:list Z) (a:Z) (ra s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (fr:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation sp := (wz (ac_s1 F)).
#[local] Abbreviation s0 := (wz (ac_sp F)).
#[local] Abbreviation gp := (wz (ac_gp F)).
#[local] Abbreviation tp := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP).
#[local] Abbreviation fk := (ac_fk (arm_ctxA F FB)).
#[local] Abbreviation lb := (ac_lb F++LA).
#[local] Abbreviation depth := (32976:Z).
#[local] Abbreviation pre ticks := (@GzOpenSAU.cpreA rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
  GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)
  depth ticks (ac_L F) R m s d lb lbl fk ra sp tp fc (ac_lo F) (ac_ab F)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  depth sp tp (ac_L F) R lb lbl fk (fun _=>False) (ac_lo F) m).
#[local] Abbreviation raw := (@GzOpenSAU.gz_open_post_atA rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
  depth ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc (ac_L F) R lb lbl fk (ac_lo F) (ac_ab F) m d).
Definition landing ticks (X:footprint->mem->Prop) (v:option GzStateS.gzst*DS) sx Rx ms :=
  let '(r,dx):=v in exists (p:Z) (mx:mem) lblx (fr':bvmap 5 word) (fc':bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr' (ret_pc ra) fc' None mx (seg_rom psegsAUS) /\
    GzipOpenDriverAU.returned r (arm_ctxA F FB) Rx dx sx mx c LA lblx p (GzipOpenEffectsAU.slot_n mode) /\
    GzipOpenEffectsAU.result d dx r ticks (GzipOpenEffectsAU.slot_n mode) s sx /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ fpA F Rx /\
    presFA AI (arm_ctxA F FB) (fun _=>False) m mx /\
    (forall x,ac_s1 F<=x<2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m mx x) /\
    frm0 fc' /\ dinv dx /\ X Rx mx.
Hypotheses (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) (align:FB mod 64=0)
  (fp:fpA F R) (inv:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI (arm_ctxA F FB) R d s m c LA lbl err)
  (di:dinv d) (reserve:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv) (ra_even:bv_unsigned ra mod 2=0) (frm:frm0 fc) (kit:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m).
#[local] Abbreviation n := (Z.of_nat (length (mode++[0]))).
Hypotheses (ml:FB<=a) (mh:a+n<=FB+1024) (mbytes:bytes_at psegsAUS m a (map (Z_to_bv 8) (mode++[0])))
  (mchars:Forall (fun x=>0<x<256) mode) (mshadow:GzOpenSAU.str_shA R m a n n).
Lemma close ticks X r dx sx Rx ms :
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+ticks<2^31 ->
  raw (r,dx) sx Rx ms -> GzipOpenEffectsAU.result d dx r ticks (GzipOpenEffectsAU.slot_n mode) s sx ->
  (forall mx lblx fc',post sx dx mx lblx fc' (ac_ab F) Rx -> X Rx mx) ->
  landing ticks X (r,dx) sx Rx ms.
Proof. intros; eapply GzipOpenMachineAU.close; eassumption. Qed.
Lemma arena pid base size labels :
  In (pid,base,size) LA -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.HB pid base size) (GzCallAU.gz_blocksA lb labels fk).
Proof. intros; eapply GzipOpenMachineAU.arena; eassumption. Qed.
Lemma pathname pid base capacity path ptr t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  DState.d_alloc_n d+2<2^31 ->
  GzOpenSAU.gz_open_unwA (ac_L F) m sp s0 -> In (pid,base,capacity) LA -> base<=ptr ->
  ptr+Z.of_nat (length path)+1<=base+capacity -> bytes_at psegsAUS m ptr (map (Z_to_bv 8) path++[Z_to_bv 8 0]) ->
  Forall (fun x=>0<x<256) path -> Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path (-1) mode d) s (landing 2 (fun Rx mx=>MessageStringAU.string_data Rx mx ptr path /\ SAU_fr_RK.astr_keepSAU m mx))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ptr) (wz a) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAUS.f_gzopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros cap unwind member start limit bytes chars size.
  destruct (GzipOpenDriverAU.entry resv F FB R d s m c LA lbl err depth 2 ra fc ok stack fp inv di cap reserve
    ltac:(lia) ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia) ra_even frm kit) as (entry & pin & prefix & er).
  pose proof entry as [(heap & _) (_ & _ & _ & _ & _ & _ & _ & floor & _)].
  pose proof (arena _ _ _ lbl member) as source.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap source) as (lower & _ & upper).
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in lower,upper.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake) as (low & _ & top & _). pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
  assert (mw:bv_unsigned (wz a)=a) by (apply unsigned_lit;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in low;lia).
  assert (pw:bv_unsigned (wz ptr)=ptr) by (apply unsigned_lit;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in lower;lia).
  destruct (di_ids _ di) as [ids nd].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipOpenEffectsAU.pathname resv d R s raw _ path mode);first [eassumption|lia|idtac].
    eapply (OpenCombined.pathname resv depth 2 (ac_L F) R m s d lb lbl fk (ac_lo F) (ac_ab F) path mode pid base capacity SAU_DS_FKC FB 1024).
    all: rewrite ?mw,?pw;first [eassumption|solve [left;reflexivity]|solve [Z.div_mod_to_equations;lia]|idtac].
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in lower;lia.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in low;lia.
    + pose proof ok as (_ & lo & room & bound & high & _). rewrite !unsigned_lit by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
      unfold SAU_DS_FRAME in stack;lia.
  - intros [r dx] sx Rx ms [native effects]. eapply close;[exact floor|exact cap|exact native|exact effects|].
    intros mx lblx fc' after. split; [|eapply DriverAstrOpenFrameAU.at_return;exact after]. pose proof after as [(_ & _ & _ & _ & heap' & _) _].
    pose proof (arena _ _ _ lblx member) as live.
    assert (bytes':bytes_at psegsAUS mx ptr (map (Z_to_bv 8) path++[Z_to_bv 8 0])).
    { eapply (GzipOpenStringAU.bytes resv) with (bk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.HB pid base capacity);first [eassumption|idtac].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. rewrite length_app,length_map,Nat2Z.inj_add;cbn;lia. }
    destruct (GzipOpenLengthAU.range (ac_L F) Rx _ _ mx pid base capacity ptr (Z.of_nat (length path)+1) heap' live ltac:(lia) start ltac:(lia))
      as (slack & tail & count & data & clean & win & shade).
    split;[unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in lower;lia|]. split;[exact chars|]. exists slack;split.
    + change (bytes_at psegsAUS mx ptr ((map (Z_to_bv 8) path)++([Z_to_bv 8 0]++slack))).
      rewrite app_assoc. apply (proj2 (bytes_at_app _ _ _ _ _));split;[exact bytes'|]. rewrite length_app,length_map,Nat2Z.inj_add;exact tail.
    + unfold zlength. split;[lia|]. split;[pose proof (Z.mod_pos_bound (-(ptr+(Z.of_nat (length path)+1))) 8 ltac:(lia));unfold zlength;lia|].
      exact (conj clean (conj win (conj data shade))).
Qed.
Lemma descriptor fd fdw t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  DState.d_alloc_n d+3<2^31 -> bv_signed fdw=fd -> -2^31<=fd<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) s (landing 3 (fun _ mx=>SAU_fr_RK.astr_keepSAU m mx))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 fdw (wz a) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros cap signed bounds. destruct (GzipOpenDriverAU.entry resv F FB R d s m c LA lbl err depth 3 ra fc ok stack fp inv di cap reserve
    ltac:(lia) ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia) ra_even frm kit) as (entry & pin & prefix & er).
  pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & floor & _)]. destruct (di_ids _ di) as [ids nd].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake) as (low & _ & top & _). pose proof (@ATOP_hi rc).
  assert (mw:bv_unsigned (wz a)=a) by (apply unsigned_lit;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in low;lia).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipOpenEffectsAU.descriptor resv d R s raw _ fd mode);first [eassumption|lia|idtac].
    eapply (OpenCombined.descriptor resv depth 3 (ac_L F) R m s d lb lbl fk (ac_lo F) (ac_ab F) fd mode
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw (wz a) fr fc SAU_DS_FKC FB 1024).
    all: rewrite ?mw;first [eassumption|solve [left;reflexivity]|solve [Z.div_mod_to_equations;lia]|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in low;lia].
  - intros [r dx] sx Rx ms [native effects]. eapply close;[exact floor|exact cap|exact native|exact effects|intros;eapply DriverAstrOpenFrameAU.at_return;eassumption].
Qed.
End Machine.
