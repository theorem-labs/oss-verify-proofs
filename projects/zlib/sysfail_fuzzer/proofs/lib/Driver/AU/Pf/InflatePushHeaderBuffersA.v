(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeaderEntryA InflatePushHeaderFieldsA InflatePushHeaderNoteA
  InflatePushHeaderReportA InflateCopyBodyA LiteralReportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_walk2.
Import ListNotations. Local Open Scope Z_scope.
Module Entry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderEntryA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReportA.
Module Fields := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderFieldsA.
Module Call := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderNoteA.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.
Inductive field := Extra | Name | Comment.
Definition pick {A} k (e n c:A) := match k with Extra=>e | Name=>n | Comment=>c end.
Definition after k := pick k (Some Name) (Some Comment) None.
Definition base:Z:=AddrAUS.f_report_ihdr+0xfc.
Definition pc k:=match k with Some f=>wz (base+pick f 0 32 64) | None=>H.header_return end.
Definition tag k:=pick k (DslBytes.s "  hdr_extra"%string) (DslBytes.s "  hdr_name"%string) (DslBytes.s "  hdr_comm"%string).
Definition label k:=Call.format_address+pick k 96 128 160.
Definition ptr_offset k:=pick k 8 16 24.
Definition cap_offset k:=pick k 32 36 40.
Definition data k t:=let b:=DslZlib.ib_lookup (zt_ibufs t) (zt_ihdr t) in pick k (DslZlib.ib_extra b) (DslZlib.ib_name b) (DslZlib.ib_comm b).
Definition args k t:=Entry.optional_report (tag k) (data k t).
Definition one_line what bs:=firstn 239 (DslState.report_line what 0 bs).
Definition after_d d line:=Note.vnote_dA true line d.
Definition after_c c line:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Definition update {T} (f:T->list Z->T) k t (x:T) := match data k t with Some bs=>f x (one_line (tag k) bs) | None=>x end.
Definition inside {T} (p:option field) (inner outer:T):=match p with Some _=>inner | None=>outer end.

Lemma from_table {rc:runConstT} k F R d s m c :
  MemInvAc LR HP AI F R d s m c -> zt_ihdr (d_t d)<>0 ->
  exists p cap, Fields.buffer R m (data k (d_t d)) p cap /\
    rw_cells psegsAUS m (AddrAUS.d_ihdr+ptr_offset k) [C8 (wz p)] /\
    rw_cells psegsAUS m (AddrAUS.d_ihdr+cap_offset k) [C4 (wz cap)].
Proof.
  intros opened installed. destruct (Fields.restored F R d s m c opened installed) as (h & e & n & co & pad & globals & _ & be & bn & bc).
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) globals) as [header rem1].
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) rem1) as [ce rem2].
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) rem2) as [cn rem3].
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) rem3) as [cc rem4].
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) rem4) as [le rem5].
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) rem5) as [ln rem6].
  pose proof (proj1 (ABytes.rw_cells_app _ _ _ [_] _) rem6) as [lc rem7].
  destruct k.
  - exists e; eexists;split;[exact be|exact (conj ce le)].
  - exists n; eexists;split;[exact bn|exact (conj cn ln)].
  - exists co;eexists;split;[exact bc|exact (conj cc lc)].
Qed.

Lemma writes_below F sp n : 0<=n -> forall a, outside (Note.noteWA F sp) a -> outside (Note.noteWA F (sp-n)) a.
Proof.
  intros pos a out. unfold Note.noteWA in *. cbn [outside] in *.
  assert (shadow_of (sp-n)<=shadow_of sp) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;apply Z.add_le_mono_r,Z.div_le_mono;lia).
  intuition lia.
Qed.

Section Run.
Context {rc:runConstT} (F:actxA) (sp:Z) (orig:mem) (origin:footprint)
  (outer_s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Let vm:=V_A F.
Definition frame m:=rw_cells psegsAUS m (sp-24) [C8 (wz sp);C8 outer_s0;C8 H.header_return].
Definition phase_sp k:=inside k (sp-48) sp.
Definition phase_s0 k:=inside k (wz vm) outer_s0.
Definition phase_s1 k:=inside k (wz AddrAUS.d_ihdr) (wz sp).
Definition regs k ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:=
  mkR ra (wz (phase_sp k)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (phase_s0 k) (phase_s1 k) a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
Definition preservation R m :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) origin R /\
  presFA AI F (winVA F) orig m /\ (forall a,sp<=a<2^64 -> m (Mem.wa a)=orig (Mem.wa a)).
Lemma stack_preservation m :
  0<=sp -> munch [(sp-48,sp)] orig m -> presFA AI F (winVA F) orig m -> preservation origin m.
Proof.
  intros low moved client. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
  split;[exact client|]. intros a limits. apply moved;rewrite Mem.wa_unsigned by lia;cbn [outside];intuition lia.
Qed.
Definition state k de c (r:unit*DS) s R ms :=
  snd r=de /\ fpA F R /\ MemInvAc LR HP AI F R de s (ms_mem ms) c /\
  munch (Note.noteWA F sp) orig (ms_mem ms) /\ wmono psegsAUS orig (ms_mem ms) /\
  inside k (frame (ms_mem ms)) True /\ preservation R (ms_mem ms) /\
  exists ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    frm0 fc /\ ms=MS (regs k ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) fr (pc k) fc None (ms_mem ms) (seg_rom psegsAUS).

Local Lemma call k R d s m c p cap bs tsp ra t0 t1 t2 x8 x9 a5 a6 a7 t3 t4 t5 t6 fr fc :
  actx_siteA F -> fpA F R -> MemInvAc LR HP AI F R d s m c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
  ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=tsp -> tsp<=ac_sp F-32 -> tsp mod 16=0 ->
  Fields.buffer R m (Some bs) p cap -> d_out_bytes d+239<2^63 -> frm0 fc ->
  implMDA R (DslZlibDS.zreport psa_so set_so_psa (tag k) 0 bs d) s
    (fun r sy Ry my=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Ry /\
      Note.note_postA LR HP AI F d c (one_line (tag k) bs) m tsp ra x8 x9 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sy Ry my)
    (MS (mkR ra (wz tsp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz vm) (wz (label k)) (wz 0) (wz p) (wz cap)
      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)).
Proof.
  intros site fp opened free0 free3 depth space aligned (positive & bound & length & small & typed & bytes & slice) budget rounding.
  subst cap. pose proof (@ATOP_hi rc);unfold ATOP_MAX in *. pose proof site as (_ & floor & _).
  assert (all:0<zlength bs -> shz psegsAUS m p (zlength bs) /\ rng R p (zlength bs) /\ rng R (shadow_of p) (Z.of_nat (nshz p (zlength bs)))).
  { intro nonempty. destruct (slice p (zlength bs) ltac:(lia) ltac:(lia) nonempty) as (sh & _ & rd & wr).
    split;[exact sh|]. split;[exact rd|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in wr.
    eapply ExecF.rng_sub';[exact wr|]. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  apply (LiteralReportAU.report_call F R d s m c (tag k) bs (label k) p 0 tsp).
  - exact site.
  - exact fp.
  - exact opened.
  - exact free0.
  - exact free3.
  - exact depth.
  - exact space.
  - exact aligned.
  - destruct k;vm_compute;reflexivity.
  - destruct k;cbn;lia.
  - lia.
  - exact typed.
  - exact bytes.
  - exact positive.
  - lia.
  - lia.
  - left;lia.
  - intro nz;exact (proj1 (proj2 (all nz))).
  - intro nz;exact (proj2 (proj2 (all nz))).
  - intro nz;exact (proj1 (all nz)).
  - exact budget.
  - exact rounding.
Qed.
Section Walk.
Variables (k:field) (m:mem) (R:footprint) (cap:Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Let machine pos link b0 b1 b2 b3 b4 atpc:=MS (regs pos link t0 t1 t2 b0 b1 b2 b3 b4 a5 a6 a7 t3 t4 t5 t6) fr atpc fc None m (seg_rom psegsAUS).
Let initial:=machine (Some k) ra a0 a1 a2 a3 a4 (pc (Some k)).
Let dest:=after k.
Hypotheses (valid:mem_inv psegsAUS m) (stack:0<=sp-48) (high:sp<=2^47) (access:rng R (sp-48) 48)
  (image:rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo))
  (saved:frame m).
Local Ltac static_address cell := lazymatch type of cell with rw_cells _ _ ?z _=>let a:=eval vm_compute in z in change z with a in cell end.
Local Ltac restore_cells sv :=
  let read k dst val := let r:=fresh "load" in
    assert (r:ov_read_bytes psegsAUS m (wz (sp-48+dst)) 8=Some (cbytes (C8 val))) by
      (eapply (rw_cells_read_at psegsAUS m (sp-24) _ k (C8 val) 8 _ sv);[reflexivity|reflexivity|unfold Mem.wa;f_equal;cbn;lia]);
    cbn [cbytes] in r in
  read 16%nat 40 H.header_return;read 8%nat 32 outer_s0;read 0%nat 24 (wz sp).
Lemma walk_none Q :
  rw_cells psegsAUS m (AddrAUS.d_ihdr+ptr_offset k) [C8 (wz 0)] ->
  (forall link b0 b1 b2 b3 b4, evtFA psegsAUS R Q (machine dest link b0 b1 b2 b3 b4 (pc dest))) ->
  evtFA psegsAUS R Q initial.
Proof.
  intros ptr next. restore_cells saved. destruct k;unfold initial,machine,regs,phase_s0,phase_s1,phase_sp,inside,dest,after,pick,pc,ptr_offset,base,H.header_return,frame in *;
    cbn [pick] in *;unfold H.header_return in saved;static_address ptr;do 2 zstep;try if_true.
  1,2: apply next. do 5 zstep. replace (sp-48+48) with sp by lia. apply next.
Qed.
Lemma walk_some Q p :
  0<p<2^47 -> 0<=cap<2^32 ->
  rw_cells psegsAUS m (AddrAUS.d_ihdr+ptr_offset k) [C8 (wz p)] ->
  rw_cells psegsAUS m (AddrAUS.d_ihdr+cap_offset k) [C4 (wz cap)] ->
  evtFA psegsAUS R Q (machine dest (pc dest) (wz vm) (wz (label k)) (wz 0) (wz p) (wz cap) (wz AddrAUS.f_dsl_report)) ->
  evtFA psegsAUS R Q initial.
Proof.
  intros bounds length ptr count next. restore_cells saved.
  assert (nonnull:bv_eqb (wz p) (wz 0)=false) by (rewrite bv_eqb_Z,!MState.unsigned_lit by lia;apply Z.eqb_neq;lia).
  destruct k;unfold initial,machine,regs,phase_s0,phase_s1,phase_sp,inside,dest,after,pick,pc,ptr_offset,cap_offset,base,H.header_return,label,Call.format_address,frame in *;
    cbn [pick] in *;unfold H.header_return in saved;static_address ptr;static_address count;do 2 zstep;rewrite nonnull;do 6 zstep;try (solve [rewrite AU_A20_walk2.zx32_small20 by lia;exact next]).
  do 4 zstep. replace (sp-48+48) with sp by lia. rewrite AU_A20_walk2.zx32_small20 by lia. exact next.
Qed.
End Walk.

Hypotheses (site:actx_siteA F) (stack_floor:ac_lo F<=sp-48) (deep:ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp-48)
  (space:sp<=ac_sp F-32) (aligned:sp mod 16=0)
  (free0:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
  (free3:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3).

Lemma note_state pos d c l m R r s R' ms :
  fpA F R -> munch (Note.noteWA F sp) orig m -> wmono psegsAUS orig m ->
  inside pos (frame m) True -> preservation R m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' ->
  Note.note_postA LR HP AI F d c l m (phase_sp pos) (pc pos) (phase_s0 pos) (phase_s1 pos)
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s R' ms ->
  state pos (after_d d l) (after_c c l) r s R' ms.
Proof.
  intros fp previous mono saved (prior_growth & prior_client & prior_above) grow (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc &
    mx & machine & rounding & noted & opened & client & moving & wm & above).
  assert (mem_eq:ms_mem ms=mx) by now rewrite machine.
  unfold state. rewrite mem_eq. split;[exact noted|]. split;[eapply Zone.fpA_fpk_minvc;[exact site|exact opened|exact grow|exact fp]|].
  split;[unfold after_d;rewrite <-noted;exact opened|]. split.
  - eapply munch_trans;[exact previous|]. eapply munch_weaken;[|exact moving]. destruct pos;cbn [phase_sp inside].
    + exact (writes_below F sp 48 ltac:(lia)).
    + intros a out;exact out.
  - split;[eapply wmono_trans;eassumption|]. split.
    + destruct pos;[|exact I]. unfold frame in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA;[exact saved|].
      intros a bounds within. change (sp-24<=a<sp-24+24) in within. apply above;change (sp-48<=a<2^64);lia.
    + split.
      * split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|].
        split;[eapply InflateCopyBodyA.presFA_trans23;eassumption|].
        intros a limits. rewrite above;[apply prior_above;exact limits|destruct pos;cbn [phase_sp inside];lia].
      * exists (pc pos),t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc. split;[exact rounding|].
      unfold regs. rewrite machine. destruct pos as [k|];[destruct k|];rewrite MState.ret_pc_even by (vm_compute;intuition congruence);reflexivity.
Qed.

Lemma run_one k t d s R ms c :
  zt_ihdr t<>0 -> d_t d=t -> d_out_bytes d+239<2^63 ->
  state (Some k) d c (tt,d) s R ms ->
  implMDA R (args k t d) s (state (after k) (update after_d k t d) (update after_c k t c)) ms.
Proof.
  intros installed table budget (_ & fp & opened & previous & mono & saved & preserved & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & fr & fc & rounding & machine).
  remember (ms_mem ms) as m eqn:memory. rewrite <- table in installed.
  destruct (from_table k F R d s m c opened installed) as (p & cap & source & pointer & count). rewrite table in source.
  pose proof opened as (la & lbl & err & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _).
  pose proof site as (_ & lo & depth & height & high & _ & _ & ceiling & _). pose proof (@ATOP_lo rc). unfold ATOP_MIN in *.
  pose proof fp as (stk_range & _ & image & _).
  assert (access:rng R (sp-48) 48) by (eapply ExecF.rng_sub;[exact stk_range|lia|lia]).
  rewrite machine. unfold args,Entry.optional_report,update.
  destruct (data k t) as [bs|] eqn:value.
  - pose proof source as (positive & upper & length & small & _). pose proof (@ATOP_hi rc);unfold ATOP_MAX in *.
    apply InflateCopyBodyA.implMDA_prefix23. eapply walk_some with (p:=p) (cap:=cap);
      try first [exact valid|exact access|exact image|exact saved|exact pointer|exact count|solve [unfold zlength in *;lia]].
    apply ExecF.evtF_done. unfold regs. eapply Impl.implMDA_mono.
    + eapply (call k R d s m c p cap bs (phase_sp (after k)) (pc (after k)));
        first [exact site|exact fp|exact opened|exact free0|exact free3|exact source|exact budget|exact rounding|
          solve [destruct k;unfold phase_sp,after,inside,pick;Z.div_mod_to_equations;lia]].
    + intros r sy Ry my (growth & result). eapply note_state;[exact fp|exact previous|exact mono| |exact preserved|exact growth|exact result].
      destruct k;[exact saved|exact saved|exact I].
  - change (p=0) in source. subst p. apply Impl.implMDA_ret. eapply walk_none;
      try first [exact valid|exact access|exact image|exact saved|exact pointer|solve [lia]].
    intros link b0 b1 b2 b3 b4. apply ExecF.evtF_done. unfold state. cbn [fst snd ms_mem].
    split;[reflexivity|]. split;[exact fp|]. split;[exact opened|]. split;[exact previous|]. split;[exact mono|].
    split;[destruct k;[exact saved|exact saved|exact I]|]. split;[exact preserved|].
    exists link,t0,t1,t2,b0,b1,b2,b3,b4,a5,a6,a7,t3,t4,t5,t6,fr,fc. exact (conj rounding eq_refl).
Qed.
Lemma after_d_facts d l :
  d_t (after_d d l)=d_t d /\ d_out_bytes (after_d d l)=d_out_bytes d+zlength l.
Proof.
  unfold after_d,Note.vnote_dA. cbv zeta;repeat match goal with |- context[if ?cond then _ else _]=>destruct cond end;split;reflexivity.
Qed.
Lemma update_facts k t d :
  d_t (update after_d k t d)=d_t d /\ d_out_bytes (update after_d k t d)<=d_out_bytes d+239.
Proof.
  unfold update. destruct (data k t) as [bs|];[|split;[reflexivity|lia]].
  pose proof (after_d_facts d (one_line (tag k) bs)) as [table out].
  split;[exact table|rewrite out]. apply Z.add_le_mono_l. unfold one_line,zlength.
  exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 (DslState.report_line (tag k) 0 bs))).
Qed.

Theorem run_three t d s R ms c :
  zt_ihdr t<>0 -> d_t d=t -> d_out_bytes d+3*239<2^63 ->
  state (Some Extra) d c (tt,d) s R ms ->
  implMDA R (bindD (args Extra t) (fun _=>bindD (args Name t) (fun _=>args Comment t)) d) s
    (state None (update after_d Comment t (update after_d Name t (update after_d Extra t d)))
                (update after_c Comment t (update after_c Name t (update after_c Extra t c)))) ms.
Proof.
  intros installed table budget initial. eapply InflateCopyBodyA.implMDA_bindD23.
  - exact (run_one Extra t d s R ms c installed table ltac:(lia) initial).
  - intros [] d1 s1 R1 m1 st1. pose proof (proj1 st1) as equal1. cbn [snd] in equal1. subst d1.
    pose proof (update_facts Extra t d) as [tab1 out1].
    eapply InflateCopyBodyA.implMDA_bindD23.
    + eapply (run_one Name t);[exact installed|congruence|lia|exact st1].
    + intros [] d2 s2' R2 m2 st2. pose proof (proj1 st2) as equal2. cbn [snd] in equal2. subst d2.
      pose proof (update_facts Name t (update after_d Extra t d)) as [tab2 out2].
      eapply (run_one Comment t);[exact installed|congruence|lia|exact st2].
Qed.
End Run.
