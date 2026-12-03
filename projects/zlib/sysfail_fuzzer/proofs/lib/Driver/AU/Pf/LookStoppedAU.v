(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Mem Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzCallAU GzRepsCAU GzEntryKitAU ZliftSKitA
  GzLeafKeepAU GzRepsCKeepAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookExistingAU DirectBindingAU GzipReadModeAU GzRdOpsNrPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition input_call g := (gz_junk g=0 -> gz_avail_in g=0) /\ (gz_junk g<>0 -> gz_direct g<>(-1)).
Definition idle g := GzReadM.gz_serious g=true \/ (gz_eof g<>0 /\ gz_avail_in g=0).
Definition terminal g := gz_size g<>0 /\ input_call g /\ idle g.
Definition result g := if GzReadM.gz_serious g then -1 else 0.

Local Lemma bind_return {S X Y:Type} (x:X) (k:X->ZIface.SM S Y) s :
  ZIface.sbind (ZIface.sret x) k s=k x s.
Proof. reflexivity. Qed.

Lemma model g : terminal g -> forall sy,
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g sy=ZIface.sret (result g,g) sy.
Proof.
  intros (allocated & [empty sniff] & idle0) sy.
  assert (availability:GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g=
    ZIface.sret (result g,g)).
  { unfold GzReadM.gz_avail_m,result. fold (GzReadM.gz_serious g).
    unfold idle in idle0. destruct (GzReadM.gz_serious g);[reflexivity|].
    destruct idle0 as [bad|[eof _]];[discriminate|]. apply Z.eqb_neq in eof. rewrite eof;reflexivity. }
  unfold GzReadFuel.rd_look,GzReadM.gz_look_m,GzReadM.gz_look_alloc.
  apply Z.eqb_neq in allocated. rewrite allocated. cbn [negb]. rewrite bind_return. cbn [negb].
  destruct (Z.eqb_spec (gz_junk g) 0) as [zero|present].
  - rewrite (empty zero),Z.eqb_refl,Bool.orb_true_r. cbn [andb]. rewrite availability,bind_return.
    unfold result. destruct (GzReadM.gz_serious g);[reflexivity|]. rewrite (empty zero);reflexivity.
  - specialize (sniff present). apply Z.eqb_neq in sniff. rewrite sniff. cbn [orb]. rewrite availability,bind_return.
    unfold idle in idle0. unfold result. destruct (GzReadM.gz_serious g);[reflexivity|].
    destruct idle0 as [bad|[_ none]];[discriminate|]. rewrite none;reflexivity.
Qed.

Theorem at_stopped {rc:runConstT} resv D p g d st :
  112+80<=D -> terminal g -> DirectBindingAU.look_at resv D p g d st.
Proof.
  intros depth failed v1 v2 L R lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B (addr & -> & ->) entry represented owned
    (positive & (read & have) & wq & ui & msg & wb & look & low & sum) data (_ & locale) _ _.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (result g,g) d st).
  { exact (model g failed (ZHooksS.gs0 d)). }
  destruct failed as (allocated & [empty sniff] & idle0).
  eapply evtF_cut.
  - exact (LookExistingAU.start resv D L R m st d lb lib fk ra sp gp tp t0 t1 t2 s0 s1 a0 v1 v2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B p g ltac:(lia) addr allocated entry locale represented owned read).
  - intros state (j & mid & -> & footprint & mono & entered & pinned & handle & frame).
    eapply evtF_mono.
    { unfold LookExistingAU.dispatch. destruct (Z.eqb_spec (gz_junk g) 0) as [clear|some].
      - rewrite (empty clear),Z.eqb_refl.
        eapply LookExistingAU.stopped with (D:=D)(m0:=m)(c11:=s11);first [eassumption|exact idle0|reflexivity|right;reflexivity|solve [intros;split;reflexivity]].
      - specialize (sniff some). apply Z.eqb_neq in sniff. rewrite sniff.
        eapply LookExistingAU.stopped with (D:=D)(m0:=m)(c11:=s11);first [eassumption|exact idle0|reflexivity|left;reflexivity|solve [intro;discriminate]]. }
    intros ms (x1 & x2 & mf & -> & writes & writable & valid & restored).
    pose proof entry as [(heap & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
    change (lo<=bv_unsigned sp-D) in room. unfold GzCallAU.GZA_PAGE in floor.
    pose proof (GzEntryKitAU.gz_chg_of_munchA m mf lo (bv_unsigned sp) (112+80) ltac:(lia) ltac:(lia) writes writable) as changes.
    assert (returned:GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA mf (LibBlkMapA.bmapA (DState.d_blocks d) lib) p g).
    { eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo)(sp:=bv_unsigned sp).
      - apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA.
      - apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA.
      - exact represented.
      - exact owned.
      - intros k member. eapply (GzCallInstSAU.gzc_aheap_below_lawA (@AInstanceFSAU.AI_SA rc) L R _ _ m (GzCallAU.to_ablockS k) heap).
        unfold GzCallAU.gz_blocksA. apply in_or_app;left;now apply in_map.
      - lia.
      - exact writable.
      - exact (proj2 changes). }
    exists t0,t1,t2,x1,x2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F,fc,mf,lib.
    split;[reflexivity|]. split;[eapply GzRdOpsNrPfAU.nr_callpostA with (RNG:=R);first [eassumption|GzipReadModeAU.frame_law]|].
    split;[intros id e k _ _ hit;eapply LibBlkMapA.bmapA_In;exact hit|]. split;[exact owned|].
    split;[exact data|]. split;[|split;[intros id _ _;reflexivity|exact (conj msg wb)]].
    split;[exact (conj returned read)|]. split;[exact wq|]. split;[exact ui|].
    intros copy. change (gz_how g=COPY) in copy. rewrite look in copy;discriminate.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDirectAU DriverAstrDirectCallAU.

Lemma terminal_dec g : {terminal g}+{~terminal g}.
Proof.
  unfold terminal,input_call,idle. destruct (Z.eq_dec (gz_size g) 0),(Z.eq_dec (gz_junk g) 0),
    (Z.eq_dec (gz_avail_in g) 0),(Z.eq_dec (gz_direct g) (-1)),(GzReadM.gz_serious g),(Z.eq_dec (gz_eof g) 0);intuition congruence.
Qed.

Definition remaining {rc:runConstT} resv d : Prop :=
  ltac:(let contract:=eval hnf in (DriverAstrDirectAU.selected_read resv d) in
    lazymatch contract with forall F FB R dx s m c i e g p, @?rest F FB R dx s m c i e g p =>
      exact (forall F FB R dx s m c i e g p, ~terminal g -> rest F FB R dx s m c i e g p)
    end).
Theorem at_selected {rc:runConstT} resv d : remaining resv d -> DriverAstrDirectAU.selected_read resv d.
Proof.
  intros rest F FB R dx s m c i e g p pc found inv source look.
  destruct (terminal_dec g) as [failed|other].
  - apply at_stopped;[change (112+80<=DriverAstrDirectCallAU.look_depth);vm_compute;discriminate|exact failed].
  - exact (rest F FB R dx s m c i e g p other pc found inv source look).
Qed.
