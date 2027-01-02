(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeaderReportA InflatePushHeaderFieldsA InflatePushHeaderNoteA InflatePushHeaderEntryA InflatePushHeaderBuffersA
  InflatePushMessageA InflatePushCountersA InflatePushGuardA InflatePushReportOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen RihLinesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import ListNotations. Local Open Scope Z_scope.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Message := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushMessageA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReportA.
Module Fields := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderFieldsA.
Module Call := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderNoteA.
Module Entry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderEntryA.
Module Buffers := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderBuffersA.
Module Line := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.report_ihdr_siteS_proof.
Section Header.
Context {rc:runConstT} (F:actxA) (FB:Z) (c:vmc) (hn pv:Z) (input:list Z) (cap fl:N) (s0 s2 s3 s4_other:word)
  (zr:ZRet) (dc:DS) (Rc:footprint) (mc:machine_state) (dm:DS) (sm:PStateA) (Rm:footprint) (mm:machine_state).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Let after_line v l:=U_vnote.vnote_vmc 1 v l (U_vnote.vnote_emitted v (zlength l)).
Let status_line:=S_A20_proof.push_line20 (DslZlib.WB_OF hn) flush (zlength input) (Z.of_N cap) code (zlength input-zr_consumed zr).
Let output_line:=firstn 239 (DslState.report_line InflatePushReportOutputA.what code (zr_output zr)).
Let cm:=after_line (after_line (after_line (after_line c status_line) output_line) (InflatePushCountersA.line (zr_strm zr)))
                   (note_msg_siteSA.nm_lineSA (zr_strm zr)).

Let g:=DslZlib.hd_lookup (zt_heads (d_t dm)) (zt_ihdr (d_t dm)).

Let t:=d_t dm.
Let lines:=RihLinesS.rih_lines t.
Let stages:=Buffers.state G sp (ms_mem mm) Rm s0 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code).
Definition post:=stages None (fold_left Buffers.after_d lines dm) (fold_left Buffers.after_c lines cm).

Theorem report :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  fpA F Rc -> d_out_bytes dm+4*239<2^63 ->
  Message.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  implMDA Rm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr"%string) dm) sm post mm.
Proof.
  intros ctx top fake fp budget message.
  destruct (ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  pose proof ctx as (aligned & floor & depth & height & ceiling & _ & _ & layout & _).
  assert (bottom:ac_lo G<=sp-48) by (change (ac_lo F<=sp-48);unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (sp_nonnegative:0<=sp) by (pose proof (@ATOP_lo rc);unfold ATOP_MIN,sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
  assert (grow:forall ma mb, munch [(sp-48,sp)] ma mb -> munch (Note.noteWA G sp) ma mb).
  { intros ma mb changed. eapply munch_weaken;[|exact changed]. intros a outside_region. unfold Note.noteWA in outside_region;cbn [outside] in *;intuition lia. }
  destruct (Z.eq_dec (zt_ihdr t) 0) as [absent|installed].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + exact (H.after_message_absent F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc dm sm Rm mm ctx top fake fp absent message).
    + intros r sh Rh mh (-> & -> & -> & frame & opened & moved & wm & client & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 &
        t3 & t4 & t5 & t6 & fr & fc & rounding & machine).
      unfold post,stages,lines,RihLinesS.rih_lines,Buffers.state. rewrite absent,Z.eqb_refl. cbn [fold_left snd].
      split;[reflexivity|]. split;[exact frame|]. split;[exact opened|]. split;[now apply grow|]. split;[exact wm|].
      split;[exact I|]. split;[now apply Buffers.stack_preservation|]. exists H.header_return,t0,t1,t2,(wz vm),(wz 0),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc.
      exact (conj rounding machine).
  - pose proof message as (growth & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 &
      b28 & b29 & b30 & b31 & fr & fc & m & machine & rounding & noted & inv & _).
    change (MemInvAc LR HP AI G Rm dm sm m cm) in inv.
    pose proof (AFpZoneSAU.fpA_fpk_minvc AI LR HP G Rc Rm Rm dm sm m cm site inv growth fp) as foot.
    destruct (Fields.restored G Rm dm sm m cm inv installed) as (h & e & n & cc & pad & _ & (_ & _ & _ & _ & (_ & _ & time & _ & _ & xlen & _) & _) & _).
    pose proof (Line.rih_note_line_lenS g time xlen) as length.
    eapply (Entry.report_present F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc dm sm Rm mm);
      [exact ctx|exact top|exact fake|exact fp|exact installed|lia|exact message|].
    intros dh sh Rh mh (mx & junk & changed & wm & client & saved & grew & result).
    pose proof (proj2 (proj1 (ABytes.rw_cells_app _ _ _ (Call.stack_args g++[CB 8 junk]) [C8 (wz sp);C8 s0;C8 H.header_return]) saved)) as saves.
    change (rw_cells psegsAUS mx (sp-48+24) [C8 (wz sp);C8 s0;C8 H.header_return]) in saves.
    replace (sp-48+24) with (sp-24) in saves by lia.
    pose proof (Buffers.note_state G sp (ms_mem mm) Rm s0 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code)
       site (Some Buffers.Extra) dm cm (RihLinesS.rih_note_line g) mx Rm (tt,dh) sh Rh mh foot (grow _ _ changed) wm saves (Buffers.stack_preservation G sp (ms_mem mm) Rm mx sp_nonnegative changed client) grew result) as start.
    pose proof (proj1 start) as ds. cbn [snd] in ds. subst dh.
    pose proof (Buffers.after_d_facts dm (RihLinesS.rih_note_line g)) as [same out].
    pose proof (Buffers.run_three G sp (ms_mem mm) Rm s0 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code)
      site bottom ltac:(change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp-48);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SAU_DS_FRAME in *;lia)
      ltac:(change (sp<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia)
      ltac:(unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia) free0 free3
      t _ sh Rh mh _ installed same ltac:(lia) start) as finished.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact finished|].
    intros r sy Ry my final. unfold post,stages,lines,RihLinesS.rih_lines. apply Z.eqb_neq in installed as branch. rewrite branch.
    unfold Buffers.update,Buffers.data,Buffers.tag,Buffers.pick,RihLinesS.rih_opt in final|-*.
    set (b:=DslZlib.ib_lookup (zt_ibufs t) (zt_ihdr t)) in *. fold g in final|-*. destruct b as [eb nb cb];cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm] in *.
    destruct eb,nb,cb;exact final.
Qed.

Local Lemma note_handles d l : d_h (Buffers.after_d d l)=d_h d.
Proof. unfold Buffers.after_d,Note.vnote_dA;cbv zeta;repeat match goal with |- context[if ?b then _ else _]=>destruct b end;reflexivity. Qed.

Local Lemma fold_bounds ls d :
  Forall (fun l=>zlength l<=239) ls ->
  d_h (fold_left Buffers.after_d ls d)=d_h d /\ d_out_bytes (fold_left Buffers.after_d ls d)<=d_out_bytes d+239*zlength ls.
Proof.
  revert d. induction ls as [|l ls ih];intros d typed;[split;[reflexivity|change (d_out_bytes d<=d_out_bytes d+239*0);lia]|].
  inversion typed as [|? ? len rest];subst. cbn [fold_left]. destruct (ih (Buffers.after_d d l) rest) as [handles volume].
  rewrite note_handles in handles. rewrite (proj2 (Buffers.after_d_facts _ _)) in volume.
  split;[exact handles|unfold zlength in *;cbn [List.length];rewrite Nat2Z.inj_succ;lia].
Qed.

Lemma line_bounds m :
  MemInvAc LR HP AI G Rm dm sm m cm -> Forall (fun l=>zlength l<=239) lines /\ zlength lines<=4.
Proof.
  intro inv. unfold lines,RihLinesS.rih_lines. destruct (zt_ihdr t=?0) eqn:zero;[split;[constructor|change (0<=4);lia]|].
  apply Z.eqb_neq in zero. destruct (Fields.restored G Rm dm sm m cm inv zero) as (h & e & n & cc & pad & _ & (_ & _ & _ & _ & (_ & _ & time & _ & _ & xlen & _) & _) & _).
  pose proof (proj2 (Line.rih_note_line_lenS g time xlen)) as size. fold g.
  assert (cut:forall what bs,zlength (firstn 239 (DslState.report_line what 0 bs))<=239)
    by (intros;exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 _))).
  destruct (DslZlib.ib_lookup (zt_ibufs t) (zt_ihdr t)) as [[eb|] [nb|] [cb|]];
    cbn [DslZlib.ib_extra DslZlib.ib_name DslZlib.ib_comm RihLinesS.rih_opt app];
    (split;[repeat (apply Forall_cons;[first [exact size|apply cut]|]);apply Forall_nil|unfold zlength;cbn [List.length];lia]).
Qed.

Lemma effects dh sh Rh mh :
  Message.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  post (tt,dh) sh Rh mh -> fpA F Rh /\ d_h dh=d_h dm /\ d_out_bytes dh<=d_out_bytes dm+4*239.
Proof.
  intros (_ & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 &
    fr & fc & m & _ & _ & _ & inv & _) (equal & frame & _).
  change (dh=fold_left Buffers.after_d lines dm) in equal. subst dh.
  change (MemInvAc LR HP AI G Rm dm sm m cm) in inv.
  pose proof (line_bounds m inv) as bounds.
  destruct bounds as [typed count]. destruct (fold_bounds lines dm typed) as [handles volume].
  split;[exact frame|]. split;[exact handles|]. lia.
Qed.

Theorem after_counted_ready dout Ro mso sc :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  fpA F Ro -> d_out_bytes dout+6*239<2^63 ->
  InflatePushCountersA.counter_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dout Ro mso (tt,dc) sc Rc mc ->
  Message.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  d_h dm=d_h dout /\ d_out_bytes dm<=d_out_bytes dout+2*239 /\
  implMDA Rm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr"%string) dm) sm post mm.
Proof.
  intros ctx top fake fp reserve (mx & changed & wm & _ & grew & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 &
     u28 & u29 & u30 & u31 & fr & fc & m & machine & round & counted & opened & _) message.
  pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  pose proof (AFpZoneSAU.fpA_fpk_minvc AI LR HP G Ro Rc Rc _ _ _ _ site opened grew fp) as frame.
  pose proof message as (_ & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 &
    b28 & b29 & b30 & b31 & fr' & fc' & m' & machine' & round' & noted & _).
  change (dc=Buffers.after_d dout (InflatePushCountersA.line (zr_strm zr))) in counted.
  change (dm=Buffers.after_d dc (note_msg_siteSA.nm_lineSA (zr_strm zr))) in noted.
  assert (cap1:1<=zlength (InflatePushCountersA.line (zr_strm zr))<=239) by apply InflatePushCountersA.Lines.tin_line_len.
  assert (cap2:zlength (note_msg_siteSA.nm_lineSA (zr_strm zr))<=239).
  { unfold note_msg_siteSA.nm_lineSA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU.
    destruct (zs_msg (zr_strm zr)=?MSG_NULL).
    - change (11<=239);lia.
    - exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 _)). }
  assert (volume:d_out_bytes dm<=d_out_bytes dout+2*239) by
    (rewrite noted,(proj2 (Buffers.after_d_facts _ _)),counted,(proj2 (Buffers.after_d_facts _ _));lia).
  split;[now rewrite noted,note_handles,counted,note_handles|]. split;[exact volume|].
  apply report;[exact ctx|exact top|exact fake|exact frame|lia|exact message].
Qed.
Definition after_counted dout Ro mso sc ctx top fake fp reserve counted message :=
  proj2 (proj2 (after_counted_ready dout Ro mso sc ctx top fake fp reserve counted message)).
End Header.
