(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateNumbersA MutateMaskFrameA MutateAllocationA
 MutateSpillsA MutateMissingA InflateCopyBodyA RealOutFrameA FileHeapA SA_A27_s4 SA_A27_s4_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA A_hinsPfA A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel MutateOperands MutateAllocationModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA DriverSyncUnwindA.
Import ListNotations. Local Open Scope Z_scope.
Module Nums := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateNumbersA.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateAllocationA.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateMaskFrameA.
Module Spills := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateSpillsA.
Module Frame := Alloc.Frame.
Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ProgramInputA.
Module M := MutateAllocationModel.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.
Local Notation wz := (Z_to_bv 64).
Local Notation mutate resv := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_mutate (amallocD resv) afreeD psa_so set_so_psa).
Local Ltac move_cell old writes mono vm_below depth top := eapply rw_cells_transport;[exact old|exact writes|exact mono|];
  clear -vm_below depth top;cbn [disjoint_from cells_size csize fst snd];unfold SA_V_SIZE,ARM_STACK_A,SA_DS_FRAME in *;intuition lia.
Section Request.
Context {rc:runConstT} (resv:list (Z*Z)).
Lemma oversize F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask
   ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
   Alloc.facts resv d0 dy bit mode bs n off len mask -> 65536<M.requested mode off n ->
   MemInvAc LR HP AI (arm_ctxA F FB) R dy s mx cx -> Frame.frame F FB sv mx (wz n) -> dfkA FB mx ->
   presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mx -> frm0 fc ->
   implMDA R (mutate resv d0) s (Alloc.final F FB R d0 m0 sv)
     (MS (arm_regsSA F FB (wz DSL_SKIP) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz SA_DEPI) fc None mx (seg_rom psegsAS)).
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
    presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m3 -> Alloc.saved F m3 bit mode pv n len mask ->
    Alloc.memory resv F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask pv raw).
  { intros m3 inv3 frame3 fake3 kept3 saved3.
    destruct (FileHeapA.bytes_in_handle F FB R dy s m3 cy pv i e ok top inv3 valid3 small index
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
  pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F ok)) as vm_below.
  assert (range:rng R (ac_s1 F+48) 72).
  { eapply ExecF.rng_sub';[exact (proj1 fp)|]. unfold ARM_STACK_A,SA_DS_FRAME in *;lia. }
  assert (high:HIGHMEM_LO<=ac_s1 F) by (unfold HIGHMEM_LO,ATOP_MIN,ARM_STACK_A,SA_DS_FRAME in *;lia).
  pose proof (M.bounds mode off n off_bound ltac:(lia)) as (offset_bound & wanted_bound).
  apply C.implMDA_prefix23. unfold arm_regsSA.
  destruct spills as ((ptr_cell & bit_cell & km) & offset_cell).
  destruct (proj1 (rw_cells_app _ _ _ [C8 (wz (MutateModel.kind bit))] [C8 (wz (Z.of_N mode))]) km) as [_ mode_cell].
  change (rw_cells psegsAS m (ac_s1 F+72+8) [C8 (wz (Z.of_N mode))]) in mode_cell.
  replace (ac_s1 F+72+8) with (ac_s1 F+80) in mode_cell by lia.
  assert (wanted:SA_A27_s4_stmt.sa27_newn (Z.of_N mode) (off mod n) n=M.requested mode off n).
  { unfold SA_A27_s4_stmt.sa27_newn,M.requested. destruct (N.eqb_spec mode 1);destruct (Z.eqb_spec (Z.of_N mode) 1);try lia;reflexivity. }
  eapply (SA_A27_s4.sa27_s4 _ R (ac_s1 F) (ac_s1 F) (V_A F) n off len (Z.of_N mode) cx pg m fr fc);
    first [eassumption|unfold SA_V_SIZE,VSIZE,SA_DS_FRAME,ARM_STACK_A in *;lia|idtac].
  - intros full big m3 vat3 _ mi3 _ _ _ written mono y10 y11 y12 y13 y14.
    assert (changed:munch (Cursor.changes F) m m3).
    { eapply munch_weaken;[|exact written]. intros x out. clear -out;cbn [Cursor.changes outside] in *;intuition lia. }
    destruct (Cursor.advance F FB sv R d2 s m m3 cx (wz n) pc ok top block current frame fake cursor_bound vat3 changed mono mi3)
      as (inv3 & frame3 & fake3 & keep3).
    apply ExecF.evtF_done. eapply (oversize F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask);
      first [exact facts|eassumption|eapply C.presFA_trans23;[exact kept|exact keep3]
       |clear -full big;unfold M.requested;destruct (N.eqb_spec mode 1);lia].
  - intros permitted m3 vat3 _ mi3 _ _ _ mask_cell written mono y12 y13 y14.
    assert (changed:munch (Cursor.changes F) m m3).
    { eapply munch_weaken;[|exact written]. intros x out. clear -out;cbn [Cursor.changes outside] in *;intuition lia. }
    destruct (Cursor.advance F FB sv R d2 s m m3 cx (wz n) pc ok top block current frame fake cursor_bound vat3 changed mono mi3)
      as (inv3 & frame3 & fake3 & keep3).
    assert (saved3:Alloc.saved F m3 bit mode pv n len mask).
    { split;[move_cell ptr_cell written mono vm_below depth top|]. split;[rewrite mk;exact mask_cell|].
      split;[move_cell bit_cell written mono vm_below depth top|move_cell km written mono vm_below depth top]. }
    apply ExecF.evtF_done. rewrite wanted.
    eapply (next F FB sv R d0 dy s m0 m3 cy bit mode bs n off len mask pv raw).
    + exact (pack m3 inv3 frame3 fake3 (C.presFA_trans23 AI _ _ _ _ _ kept keep3) saved3).
    + clear -permitted offset_bound. unfold M.requested;destruct (N.eqb_spec mode 1);[destruct (off mod n=?0)|];lia.
    + exact round.
Qed.
End Request.
