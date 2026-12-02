(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateNumbersAU MutateMaskFrameAU MutateAllocationAU
 MutateSpillsAU MutateMissingAU InflateCopyBodyA RealOutFrameAU FileHeapAU MutateOperandsWalkAU MutateInputWalkAU DeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA A_hinsPfA A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateOperands MutateAllocationModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrRepAU GzipPrintfPreservationAU.
Import ListNotations. Local Open Scope Z_scope.
Module Nums := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateNumbersAU.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateAllocationAU.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateMaskFrameAU.
Module Spills := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.MutateSpillsAU.
Module Frame := Alloc.Frame.
Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.
Module M := MutateAllocationModel.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Local Notation wz := (Z_to_bv 64).
Local Notation mutate resv := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Ltac move_cell old writes mono vm_below depth top := eapply rw_cells_transport;[exact old|exact writes|exact mono|];
  clear -vm_below depth top;cbn [disjoint_from cells_size csize fst snd];unfold SAU_V_SIZE,ARM_STACK_A,SAU_DS_FRAME in *;intuition lia.
Section Request.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma oversize F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask
   ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
   Alloc.facts resv d0 dy bit mode bs n off len mask -> 65536<M.requested mode off n ->
   MemInvAc LR HP AI (arm_ctxA F FB) R dy s mx cx -> Frame.frame F FB sv mx (wz n) -> dfkA FB mx ->
   presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx -> frm0 fc ->
   implMDA R (mutate resv d0) s (Alloc.final F FB R d0 m0 sv)
     (MS (arm_regsSAU F FB (wz DSL_SKIP) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz SAU_DEPI) fc None mx (seg_rom psegsAUS)).
Proof.
  intros (eval & budget & _ & size & _ & pos & raw & _) large current frame fake kept rounding.
  apply (C.implMDA_run23 R (mutate resv) (fun _ : DS => (DSL_SKIP,dy))).
  { intro s0. rewrite eval. apply M.oversize;first [exact size|exact large|pose proof (M.bounds mode off n raw ltac:(lia));lia]. }
  apply ExecF.evtF_done. destruct (Frame.pack _ _ _ _ _ frame) as (lo & mid & df).
  eapply Alloc.Miss.finish;first [eassumption|exists cx;exact current].
Qed.

Theorem through : Alloc.site resv -> Nums.remaining resv.
Proof.
  intros next F FB sv R d0 dx d1 d2 s m0 m cx bit mode bs_mode i e pv bs off len
    ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx fp room gz valid kit slot caller extra selected first second valid2 mode_byte chosen off_bound len_bound
    small index tag hp addr positive size body current frame fake kept spills round.
  set (n:=h_n e) in *.
  pose proof ctx as (ok & top & block & len_sv & _).
  pose proof (proj1 (proj2 (vw_cur _ (di_wf _ valid)))) as bound0.
  pose proof (MutateModel.source_frame d0 bit mode _ dx bound0 selected) as f0.
  pose proof (ArmKitPA.mf_pcA _ _ _ f0). pose proof (ArmKitPA.mf_feA _ _ _ f0).
  pose proof (M.short_frame dx ltac:(lia)) as f1. rewrite first in f1. cbn [snd] in f1.
  pose proof (ArmKitPA.mf_pcA _ _ _ f1). pose proof (ArmKitPA.mf_feA _ _ _ f1).
  pose proof (M.short_frame d1 ltac:(lia)) as f2. rewrite second in f2. cbn [snd] in f2.
  assert (program:0<zlength (d_prog d2)) by (rewrite (ArmKitPA.mf_progA _ _ _ f2),(ArmKitPA.mf_progA _ _ _ f1),
    (ArmKitPA.mf_progA _ _ _ f0);exact (proj2 room)).
  destruct (Input.available LR HP AI F FB R d2 s m cx ok top block fp current program) as
    (vat & pgm & mi & pre & stack & depth_sp & floor & sep & below_prog & plen & sh & shv & shp &
     vr & pr & img & rngs & rngi & rngv & rngvs & rngp & rngps & rel & wf).
  set (pg:=to_bytes (d_prog d2)) in *. set (raw:=U_u8.u8_val cx pg). set (pc:=U_u8.u8_pc cx).
  set (mask:=(Z.to_N raw mod 255)%N). set (dy:=sd_pc d2 pc). set (cy:=set_pc cx pc).
  pose proof (SA_A05_proof_2.cursor8_model05 HP _ _ d2 cx rel wf) as [v cursor_bound].
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d2=(raw,dy)) in v. fold pc in cursor_bound.
  assert (draw:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA 255 d2=(mask,dy))
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.choiceDA;rewrite v;reflexivity).
  assert (draws:MutateOperands.draws dx=(off,len,mask,dy)) by (unfold MutateOperands.draws;rewrite first,second,draw;reflexivity).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hinsPfA.dinv_u8DA d2 valid2) as valid3. rewrite v in valid3. cbn [snd] in valid3.
  pose proof (U_u8.u8_val_range cx pg) as raw_bound;fold raw in raw_bound.
  assert (mode_range:(mode<3)%N) by (rewrite chosen;apply N.mod_lt;lia).
  assert (mask_range:(mask<255)%N) by (apply N.mod_lt;lia).
  assert (md:Z.of_N mode=bs_mode mod 3) by (rewrite chosen,N2Z.inj_mod,Z2N.id by lia;reflexivity).
  assert (mk:Z.of_N mask=raw mod 255) by (unfold mask;rewrite N2Z.inj_mod,Z2N.id by lia;reflexivity).
  destruct body as ((o & obj & val) & count & bytes & limit & _).
  assert (facts:Alloc.facts resv d0 dy bit mode bs n off len mask).
  { split;[intro s0;rewrite <-val;eapply MutateOperands.positive;first [eassumption|lia]|].
    exact (conj (M.progress d0 bit mode _ dx off len mask dy bound0 selected draws)
       (conj valid3 (conj (eq_sym count) (conj bytes (conj size (conj off_bound (conj len_bound (conj mode_range mask_range)))))))). }
  assert (pack:forall m3,MemInvAc LR HP AI (arm_ctxA F FB) R dy s m3 cy -> Frame.frame F FB sv m3 (wz n) -> dfkA FB m3 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m3 -> Alloc.saved F m3 bit mode pv n len mask ->
    Alloc.memory resv F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask pv raw).
  { intros m3 inv3 frame3 fake3 kept3 saved3.
    destruct (FileHeapAU.bytes_in_handle F FB R dy s m3 cy pv i e ok top (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv3)) valid3 small index
      ltac:(rewrite tag;destruct bit;[right|left];reflexivity) addr) as (o' & bs' & obj' & shape & size' & bytes' & limit' & contents).
    rewrite obj in obj'. injection obj' as <-. assert (bs'=bs) by (rewrite <-val;destruct shape as [->| ->];reflexivity). subst bs'.
    destruct (contents m3 (munch_refl _ _) (wmono_refl _ _)) as (data & asan & _).
    split;[exact (conj ctx (conj fp (conj room (conj gz (conj valid (conj kit (conj slot (conj caller extra))))))))|].
    split;[exact facts|]. split;[exact raw_bound|]. split;[reflexivity|]. split.
    - exists i,e. split;[exact small|]. split;[exact index|]. split;[exact tag|]. split;[reflexivity|].
      split;[exact hp|]. split;[exact positive|]. split;[exact addr|]. split;[now exists o|].
      exact (conj count (conj bytes (conj limit (conj data asan)))).
    - exact (conj inv3 (conj frame3 (conj fake3 (conj kept3 saved3)))). }
  pose proof ok as (_ & low & depth & _ & _ & _ & _ & ceiling & _). pose proof (@ATOP_lo rc) as atop.
  pose proof (C.hn_num23 resv F FB sv ctx) as (_ & upper & _).
  pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vm_below.
  assert (range:rng R (ac_s1 F+48) 72).
  { eapply ExecF.rng_sub';[exact (proj1 fp)|]. unfold ARM_STACK_A,SAU_DS_FRAME in *;lia. }
  assert (high:HIGHMEM_LO<=ac_s1 F) by (unfold HIGHMEM_LO,ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  pose proof (M.bounds mode off n off_bound ltac:(lia)) as (offset_bound & wanted_bound).
  apply C.implMDA_prefix23. unfold arm_regsSAU.
  destruct spills as [kind_bit _].
  assert (base_slots:DeflateNewSpillAU.ctx F FB sv) by exact (conj ok (conj top (conj block len_sv))).
  assert (slots:DeflateNewSpillAU.state F FB R d2 s m cx sv) by
    exact (conj fp (conj (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) current)) (conj (Frame.pack _ _ _ _ _ frame) fake))).
  destruct (DeflateNewSpillAU.cell F FB R d2 s m cx sv 48 base_slots slots ltac:(lia)) as (_ & _ & _ & _ & _ & w48 & c48).
  destruct (DeflateNewSpillAU.cell F FB R d2 s m cx sv 56 base_slots slots ltac:(lia)) as (_ & _ & _ & _ & _ & w56 & c56).
  destruct (DeflateNewSpillAU.cell F FB R d2 s m cx sv 88 base_slots slots ltac:(lia)) as (_ & _ & _ & _ & _ & w88 & c88).
  assert (prior:rw_cells psegsAUS m (ac_s1 F+48) [C8 w48;C8 w56]).
  { apply (proj2 (rw_cells_app _ _ _ [C8 w48] [C8 w56]));split;[exact c48|].
    replace (ac_s1 F+56) with (ac_s1 F+48+8) in c56 by lia;exact c56. }
  pose proof frame as (p & q & _ & size_cell & _).
  assert (const:rng R AddrAUS.a_dsl_step_7 8).
  { eapply ExecF.rng_sub';[exact rngi|split;apply Z.leb_le;vm_compute;reflexivity]. }
  eapply MutateOperandsWalkAU.read_mask with (old48:=w48) (old56:=w56) (old88:=w88) (n:=n);
      first [eassumption|lia|idtac].
  intros m1 mi1 l_n vm1 wr1 mono1 y1 y2.
  assert (changed1:munch (Spills.changes F) m m1).
  { eapply munch_weaken;[|exact wr1]. intros x out;clear -out;cbn [Spills.changes outside] in *;intuition lia. }
  destruct (Spills.keep F FB sv R d2 s m m1 cx _ ok top block current frame fake changed1 mono1 mi1)
    as (inv1 & frame1 & fake1 & keep1).
  assert (kb1:rw_cells psegsAUS m1 (ac_s1 F+64) [C8 (wz (MutateModel.kind bit));C8 (wz (Z.b2z bit))])
    by (move_cell kind_bit wr1 mono1 vm_below depth top).
  destruct (Input.available LR HP AI F FB R d2 s m1 cx ok top block fp inv1 program) as
    (vat1 & pgm1 & mi1' & pre1 & stack1 & depth1 & floor1 & sep1 & end1 & plen1 & sh1 & shv1 & shp1 & vr1 & pr1 & img1 & rs1 & ri1 & rv1 & rvs1 & rp1 & rps1 & _).
  fold pg in pgm1,pre1. eapply ExecF.evtF_cut.
  { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R (ac_s1 F) (V_A F) cx pg (ac_lo F) m1);eassumption. }
  intros ms (r1 & z1 & z2 & z3 & z4 & z5 & m2 & -> & wr2 & mono2 & mi2 & vat2 & _).
  replace (ret_pc _) with (wz MutateOperandsWalkAU.mask_return) by (apply bv_eq;vm_compute;reflexivity).
  assert (changed2:munch (Cursor.changes F) m1 m2).
  { eapply munch_weaken;[|exact wr2]. intros x out;clear -out;cbn [Cursor.changes outside] in *;intuition lia. }
  destruct (Cursor.advance F FB sv R d2 s m1 m2 cx _ pc ok top block inv1 frame1 fake1 cursor_bound vat2 changed2 mono2 mi2)
    as (inv2 & frame2 & fake2 & keep2).
  assert (kb2:rw_cells psegsAUS m2 (ac_s1 F+64) [C8 (wz (MutateModel.kind bit));C8 (wz (Z.b2z bit))]) by (move_cell kb1 wr2 mono2 vm_below depth top).
  assert (ln2:rw_cells psegsAUS m2 (ac_s1 F+48) [C8 (wz len);C8 (wz n)]) by (move_cell l_n wr2 mono2 vm_below depth top).
  assert (vm2:rw_cells psegsAUS m2 (ac_s1 F+88) [C8 (wz (V_A F))]) by (move_cell vm1 wr2 mono2 vm_below depth top).
  assert (slots2:DeflateNewSpillAU.state F FB R dy s m2 cy sv) by
    exact (conj fp (conj (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv2)) (conj (Frame.pack _ _ _ _ _ frame2) fake2))).
  destruct (DeflateNewSpillAU.cell F FB R dy s m2 cy sv 80 base_slots slots2 ltac:(lia)) as (_ & _ & _ & _ & rng80 & w80 & c80).
  rewrite <-md. eapply MutateOperandsWalkAU.dispatch with (old:=w80);first [eassumption|lia|idtac].
  intros m3 mi3 mode3 wr3 mono3.
  assert (changed3:munch (Spills.changes F) m2 m3).
  { eapply munch_weaken;[|exact wr3]. intros x out;clear -out;cbn [Spills.changes outside] in *;intuition lia. }
  destruct (Spills.keep F FB sv R dy s m2 m3 cy _ ok top block inv2 frame2 fake2 changed3 mono3 mi3)
    as (inv3 & frame3 & fake3 & keep3).
  assert (saved3:Alloc.saved F m3 bit mode pv n len mask).
  { split;[move_cell ln2 wr3 mono3 vm_below depth top|]. split;[move_cell kb2 wr3 mono3 vm_below depth top|]. split;[exact mode3|move_cell vm2 wr3 mono3 vm_below depth top]. }
  pose proof (C.presFA_trans23 AI _ _ _ _ _ kept (C.presFA_trans23 AI _ _ _ _ _ keep1
      (C.presFA_trans23 AI _ _ _ _ _ keep2 keep3))) as preserved.
  pose proof (pack m3 inv3 frame3 fake3 preserved saved3) as ready.
  pose proof saved3 as (_ & _ & _ & vm3). pose proof frame3 as (p3 & q3 & _ & size3 & _).
  destruct (Z.eqb_spec (Z.of_N mode) 1) as [prefix|full].
  - eapply MutateInputWalkAU.allocate_prefix with (off:=off mod n) (vm:=wz (V_A F));
      first [eassumption|lia|eapply ExecF.rng_sub';[exact range|lia]|idtac].
    apply ExecF.evtF_done.
    assert (want:M.requested mode off n=(if off mod n=?0 then 1 else off mod n))
       by (clear -prefix;unfold M.requested;destruct (N.eqb_spec mode 1);[reflexivity|lia]).
    rewrite <-want; eapply (next F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask pv raw);
        first [exact ready|exact round|clear -want offset_bound;rewrite want;destruct (off mod n=?0);lia].
  - destruct (Z_le_gt_dec n 65536) as [fit|large].
    + eapply MutateInputWalkAU.allocate_full with (n:=n) (vm:=wz (V_A F));first [eassumption|lia|eapply ExecF.rng_sub';[exact range|lia]|idtac].
      apply ExecF.evtF_done.
      assert (want:M.requested mode off n=n) by (clear -full;unfold M.requested;destruct (N.eqb_spec mode 1);[lia|reflexivity]).
      eapply (next F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask pv raw) in ready;[|rewrite want;lia|exact round].
      rewrite want in ready;exact ready.
    + eapply MutateInputWalkAU.skip_oversize with (n:=n);first [eassumption|lia|eapply ExecF.rng_sub';[exact range|lia]|idtac].
      apply ExecF.evtF_done. eapply (oversize F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask);
          first [eassumption|clear -full large;unfold M.requested;destruct (N.eqb_spec mode 1);lia].
Qed.
End Request.
