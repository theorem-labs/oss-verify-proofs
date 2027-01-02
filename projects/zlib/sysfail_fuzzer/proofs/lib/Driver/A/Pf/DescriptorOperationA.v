(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk RunConst Arr Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel DescriptorSelection GzipModel FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_minvA ArmLocalKitSA DriverRuntimeKitA DriverCallerFrameA ProgramInputA DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorMemoryA DescriptorModeEntryA DescriptorEndsA DescriptorDispatchA DescriptorRouteA BuildModeDescriptorA GzipOpenModeEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DescriptorSourceA SA_A37_proof.
Module Bind:=SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Mem:=DescriptorMemoryA.
Module LR:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.
Module HP:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module Inv:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Module Input:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ProgramInputA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAS.
#[local] Abbreviation zeros := [C1 (Z_to_bv 8 0);C1 (Z_to_bv 8 0)].
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Module E:=DescriptorEndsA.
Section Select.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (lo mid:list BvBase.byte) (sv:list word) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
Context (ctx:E.context resv F fb R d s m c lo mid sv la lbl err)
  (goal:machine_state -> Prop) (exits:E.routes resv F fb R d m c goal).
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation regs := (arm_regsSA F fb).
#[local] Abbreviation live := (E.live F fb d m c).
#[local] Abbreviation command := (E.action resv d).
#[local] Abbreviation cc q := (set_pc c q).
#[local] Abbreviation dd q := (sd_pc d q).
#[local] Abbreviation vm := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation saved11 := (wz SHB).
Local Notation pc off := (wz (addr! (AddrAS.f_dsl_step+off))).
#[local] Abbreviation b := (u8_val c (to_bytes (d_prog d))).
#[local] Abbreviation src := (DescriptorModel.number b 4).
#[local] Abbreviation q := (u8_pc c).
#[local] Abbreviation red := [C1 (Z_to_bv 8 (-8));C1 (Z_to_bv 8 (-8))].
#[local] Abbreviation sh := (shadow_of fb).
#[local] Abbreviation dispatch := (DescriptorDispatchA.select resv F fb R d s m c lo mid sv la lbl err ctx goal exits).
Lemma stage W mx :
  sub_fp W (Mem.operands F) -> VAT segs mx vm (cc q) -> mem_inv segs mx -> munch W m mx -> wmono segs m mx ->
  Mem.tracked F fb m c mx q /\ rw_cells segs mx (sh+100) red.
Proof.
  intros subset cursor good write mono.
  pose proof ctx as [ok stack fake _ fp inv _ _ fk _ _ _ _ _ _ _ _ _].
  destruct (GzipOpenModeEntryA.prepare true F fb R d s m c la lbl err fp inv fk) as (old & _).
  pose proof (Mem.bounds F fb R d s m c la lbl err ok stack fake inv) as (_ & _ & apart & _).
  assert (narrow:munch (Mem.operands F) m mx) by (eapply munch_weaken;eassumption).
  split;[constructor;[exact cursor|exact good| |exact mono]|eapply rw_cells_transport;[exact old|exact narrow|exact mono|exact apart]].
  eapply munch_weaken;[|exact narrow]. intros addr outside;apply (proj2 outside).
Qed.
Lemma ready mx my : Mem.tracked F fb m c mx q -> rw_cells segs my (sh+100) zeros -> munch [(sh+100,sh+102)] mx my ->
  wmono segs mx my -> mem_inv segs my -> live my q.
Proof.
  intros track zero write mono good. pose proof ctx as [ok stack fake _ fp inv _ _ _ _ room _ _ _ _ _ _ _].
  pose proof inv as (_ & (_ & _ & cursor & _ & finish & _) & _). change (mv_pc c=d_pc d) in cursor.
  change (mv_frame_end c=d_fe d) in finish. pose proof room as ((pc_range & _) & _).
  split;[rewrite <-cursor,<-finish;apply u8_pc_mono;lia|]. split;[|exact zero].
  eapply Mem.open_step; eassumption.
Qed.
Lemma run ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9
  s10
  t3 t4 t5 t6 fr fc :
  frm0 fc ->
  evtF segs R goal (MS (regs (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9
    s10
    saved11 t3 t4 t5 t6) fr (wz (SA_ARM_ENTRY 36%N)) fc None m (seg_rom segs)).
Proof.
  intros frm. pose proof ctx as [ok stack fake align fp named saves frame fk di room bits reserve size absent gzip kit caller].
  assert (inv:MemInvAc LR.librepFullA HP.hpA AI G R d s m c) by (exists la,lbl,err;exact named).
  pose proof (Input.available LR.librepFullA HP.hpA AI F fb R d s m c ok stack fake fp inv (proj2 room)) as input.
  pose proof named as (_ & rel & wf & _).
  assert (decoded:command=DescriptorModel.after_source resv src (dd q)) by (exact (DescriptorModel.source resv HP.hpA d c (ac_pay G) (ac_cfg G) rel wf)).
  assert (small:(src<4)%N) by (apply N.mod_lt;discriminate).
  pose proof (u8_val_range c (to_bytes (d_prog d))) as byte.
  assert (number:Z.of_N src=b mod 4) by exact (DescriptorModel.unsigned_number b 4 ltac:(lia)).
  pose proof (proj1 (proj2 (proj2 fp))) as image.
  destruct (GzipOpenModeEntryA.prepare true F fb R d s m c la lbl err fp named fk) as (red0 & srange & _).
  change (rng R (sh+100) 2) in srange. pose proof (K.slot_bandsA fb fake) as (_ & _ & _ & bottom & top & _).
  assert (low:0<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS) by (vm_compute;discriminate).
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS<sh) in bottom.
  change (sh+128<=17594333495296) in top. assert (shlow:0<=sh /\ sh+102<2^47) by lia.
  unfold arm_regsSA.
  pose proof input as
    (vat & pay & mi & pre & stk & room' & high & apart & ptop & len & shb & shv & shp & vr & pr & img & rs & ri & rv & rvs & rp & rps & _).
  eapply (DescriptorSourceA.read_source goal R m vm c (to_bytes (d_prog d)));try eassumption.
  intros mx b6 cursor _ valid _ _ write mono.
  destruct (stage [(vm+16,vm+24)] mx ltac:(intros addr out;cbn [Mem.operands outside] in *;tauto) cursor valid write mono) as [tracked old].
  destruct (mv_pc c <? mv_frame_end c) eqn:remaining.
  - eapply BuildModeDescriptorA.enable_mode_buffer with (exhausted:=false);[exact (proj1 shlow)|exact (proj2 shlow)|exact valid|exact old|exact srange|].
    intros my zero write' mono' good. pose proof (ready mx my tracked zero write' mono' good) as opened.
    assert (address:Z.shiftr (vm+16) 3+SHB=Z.shiftr vm 3+SHB+2).
    { rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
    rewrite <-address,<-number. eapply dispatch; eassumption.
  - eapply BuildModeDescriptorA.enable_mode_buffer with (exhausted:=true);[exact (proj1 shlow)|exact (proj2 shlow)|exact valid|exact old|exact srange|].
    intros my zero write' mono' good. pose proof (ready mx my tracked zero write' mono' good) as opened.
    assert (index:src=0%N) by (unfold u8_val;rewrite remaining;reflexivity).
    rewrite index in decoded. eapply (DescriptorDispatchA.zero resv F fb R d s m c lo mid sv la lbl err ctx goal exits);
      [exact opened|exact frm|exact decoded].
Qed.
End Select.
Definition on_input {rc:runConstT} resv (d:DS) : Prop :=
  ltac:(let T:=eval hnf in (DriverStackOperationA.at_dispatch resv 36%N) in
    lazymatch T with forall F fb R dx,@?rest F fb R dx => exact (forall F fb R,rest F fb R d) end).

Lemma on_selected_input {rc:runConstT} resv d :
  DescriptorModeEntryA.selected resv d -> on_input resv d.
Proof.
  intros success. unfold on_input. intros until m.
  intros ok stack fake fp (c & inv) saves frame fk di room bits reserve -> -> frm file gz start.
  specialize (file ltac:(lia)).
  destruct file as [size absent]. destruct start as (kit & _ & _ & caller).
  destruct (proj1 (Inv.MemInvAc_iff LR.librepFullA HP.hpA AInstanceFSA.AI_SA _ _ _ _ _ _) inv) as (la & lbl & err & named).
  assert (align:FB mod 64=0) by (exact (FrameAlignment.A.arm_frame_aligned LR.librepFullA HP.hpA F FB RNG d s m c inv)).
  assert (ctx:E.context resv F FB RNG d s m c lo mid sv la lbl err) by (constructor;eassumption).
  eapply (Bind.implMDA_ext37 RNG _ (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io 36%N d));[intros;apply GzipModel.capped_step;[lia|exact size]|].
  pose proof (conj (E.join resv F FB RNG d s m c lo mid sv la lbl err ctx success)
                   (E.skip resv F FB RNG d s m c lo mid sv la lbl err ctx)) as exits.
  apply Bind.implMDA_prefix37.
  exact (run resv F FB RNG d s m c lo mid sv la lbl err ctx (E.goal resv F FB RNG d s m sv) exits
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    (wz FB) s7 s8 s9 s10
    t3 t4 t5 t6 FR fc frm).
Qed.

Theorem operation {rc:runConstT} resv : DescriptorModeEntryA.supplied resv -> DriverStackOperationA.at_dispatch resv 36%N.
Proof.
  intros mode F fb R d. apply on_selected_input. intros _ F' fb' R'. exact (mode F' fb' R' d).
Qed.

Theorem remaining {rc:runConstT} resv
    (mode:forall d,DescriptorSelection.missing d=false -> on_input resv d) :
  DriverStackOperationA.at_dispatch resv 36%N.
Proof.
  intros F fb R d. destruct (DescriptorSelection.missing d) eqn:missing.
  - apply on_selected_input. unfold DescriptorModeEntryA.selected. congruence.
  - exact (mode d missing F fb R).
Qed.
