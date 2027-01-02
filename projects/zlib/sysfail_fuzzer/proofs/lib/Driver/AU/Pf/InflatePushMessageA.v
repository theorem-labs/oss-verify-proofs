(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCountersA InflatePushGuardA InflatePushReportEntryA
  InflatePushReportOutputA InflateCopyBodyA QueryAccessA StreamMessageAU StreamMessageDataA StreamMessageCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS LibRepA LibRepAP ArmFrameKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.

Definition message_return := wz (addr! (AddrAUS.f_dsl_step+0x1aac+12)).
Local Lemma pointer {rc:runConstT} F R d s m c slot z ist pv :
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N ->
  h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) -> nthN slot (pws c) 0=pv ->
  0<pv /\ pv mod 8=0 /\ pv+112<=ATOP /\ rng R (pv+48) 8 /\ rng R (shadow_of(pv+48)) 1 /\
  u8ro psegsAUS m (shadow_of(pv+48)) [Z_to_bv 8 0] /\
  exists ma, rw_cells psegsAUS m (pv+48) [C8 (wz ma)] /\ (zs_msg z=MSG_NULL -> ma=0) /\
    (zs_msg z<>MSG_NULL -> 0<ma /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.msg_strSA m ma (ZApiMisc.zmsg (zs_msg z))).
Proof.
  intros (la & lbl & err & before) small selected at_slot.
  pose proof before as (_ & _ & _ & _ & _ & heap & (ha & _ & [_ reps] & _) & _).
  assert (mi:mem_inv psegsAUS m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in before;tauto).
  assert (global:glob_shzSAU m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in before;tauto).
  specialize (reps (N.to_nat slot) ltac:(lia)). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in reps. rewrite <-!nthN_nth,selected,at_slot in reps.
  destruct reps as (_ & pos & (blk & owned & bot & top) & st & _ & S & W & h & zs & _).
  change (0<pv<2^64) in pos.
  destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & msg & cell) & _ & _ & _ & _ & _ & _ & aligned & _).
  assert (listed:In blk (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact owned).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ heap listed) as (_ & _ & upper).
  pose proof (QueryAccessA.slice F R (psa_m s) m la lbl heap blk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ listed)) as slices.
  pose proof (slices (pv+48) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & access & _).
  pose proof (@ATOP_hi rc). unfold ATOP_MAX in *.
  assert (one:rng R (shadow_of(pv+48)) 1 /\ rw_cells psegsAUS m (shadow_of(pv+48)) [C1 (Z_to_bv 8 0)]).
  { apply InflatePushReportEntryA.shadow_read;[lia|lia|Z.div_mod_to_equations;lia|]. intros p n lo hi len;apply slices;lia. }
  destruct one as (shade & shadow). split;[lia|]. split;[exact aligned|]. split;[lia|]. split;[exact access|]. split;[exact shade|].
  split.
  - pose proof (SysStep.rw_cells_bytes_at _ _ _ _ shadow) as read. exact read.
  - exists ma. split;[exact cell|].
    destruct (StreamMessageAU.inflate _ _ msg) as [(null & ->)|(nz & literal)].
    + split;[reflexivity|contradiction].
    + split;[contradiction|]. intros _. split;[exact (proj1 (StreamMessageAU.decode _ _ literal))|].
      exact (StreamMessageDataA.string _ _ _ mi (proj1 global) literal).
Qed.

Section Message.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (c:vmc) (slot:N) (hn pv:Z)
 (input:list Z) (cap fl:N) (s0 s2 s3 s4_other:word) (zr:ZRet) (ist:inflate_state)
 (dr:DS) (Rr:footprint) (mr:machine_state) (dc:DS) (sc:PStateA) (Rc:footprint) (mc:machine_state).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let s11_other:=wz SHB.
Let flush:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.inf_flushes fl. Let used:=zlength (zr_output zr). Let code:=zr_rc zr.
Let status_line:=S_A20_proof.push_line20 (DslZlib.WB_OF hn) flush (zlength input) (Z.of_N cap) code (zlength input-zr_consumed zr).
Let output_line:=firstn 239 (DslState.report_line InflatePushReportOutputA.what code (zr_output zr)).
Let after_line v l:=U_vnote.vnote_vmc 1 v l (U_vnote.vnote_emitted v (zlength l)).
Let cc:=after_line (after_line (after_line c status_line) output_line) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.line (zr_strm zr)).
Definition message_post (r:unit*DS) sm Rm mm :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L G) Rc Rm /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.note_postA LR HP AI G dc cc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.nm_lineSA (zr_strm zr))
    (ms_mem mc) sp message_return s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.output_base) (wz vm) (wz code) r sm Rm mm.

Theorem after_counters :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv -> fpA F Rr -> (slot<16)%N -> nthN slot (pws c) 0=pv ->
  h_p (nthN slot (d_h dr) h_empty)=Some (ZO_inf (zr_strm zr) ist) -> d_out_bytes dr+478<2^63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.counter_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dr Rr mr (tt,dc) sc Rc mc ->
  implMDA Rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr) dc) sc message_post mc.
Proof.
  intros (ctx & top & fake & _ & _) fp small word selected budget
    (mx & spilled & writable & _ & growth & b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b28 & b29 & b30 & b31 &
      fr & fc & m & machine & rounding & noted & opened & _).
  change (dc=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA true (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.line (zr_strm zr)) dr) in noted.
  change (MemInvAc LR HP AI G Rc dc sc m cc) in opened.
  assert (same:d_h dc=d_h dr /\ d_out_bytes dc=d_out_bytes dr+zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.line (zr_strm zr))).
  { rewrite noted. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.vnote_dA;cbv zeta;repeat match goal with |- context [if ?b then _ else _] => destruct b end;split;reflexivity. }
  assert (space:d_out_bytes dc+239<2^63).
  { assert (1<=zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.line (zr_strm zr))<=239) by apply note_counters_siteA_r2_proof.tin_line_len. lia. }
  rewrite <- (proj1 same) in selected. change (nthN slot (pws cc) 0=pv) in word.
  destruct (pointer G Rc dc sc m cc slot (zr_strm zr) ist pv opened small selected word)
    as (pv_pos & aligned & limit & access & shade & shadow & ma & cell & null & string).
  destruct (ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  pose proof (AFpZoneSAU.fpA_fpk_minvc AI LR HP G Rr Rc Rc dc sc m cc site opened growth fp) as footprint.
  pose proof ctx as (stack_align & floor & depth & height & ceiling & _).
  pose proof (@ATOP_hi rc);unfold ATOP_MAX in *.
  assert (memory:ms_mem mc=m) by now rewrite machine.
  rewrite machine. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_prefix23. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.counter_return. do 3 zstep. apply ExecF.evtF_done.
  unfold message_post. rewrite memory.
  eapply (StreamMessageCallA.call G Rc dc sc m cc (zr_strm zr) pv ma sp message_return);
    first [exact site|exact footprint|exact opened|exact free0|exact free3|exact cell|exact pv_pos|exact access|exact shade|
      exact shadow|exact null|exact string|exact space|exact rounding|
      solve [change ((pv+48) mod 8=0);Z.div_mod_to_equations;lia]|solve [left;change (pv+48+8<=ac_lo F);lia]|
      solve [change (pv+48+8<=2^47);lia]|solve [change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.NOTE_STACK_A,SAU_DS_FRAME in *;lia]|
      solve [unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]].
Qed.
End Message.
