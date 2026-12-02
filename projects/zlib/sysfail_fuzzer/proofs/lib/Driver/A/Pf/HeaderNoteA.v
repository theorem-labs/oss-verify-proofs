(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA HeaderFiledA HeaderFrameA SA_A18_proof SA_A05_proof_3 ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A18_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS A_nsiteA ArmFrameKitSA A_minvA AFpZoneSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_zfmts Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q := SA_A18_proof.
Section Site.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Local Notation ctx18 := (Q.ctx18 resv).
Local Notation N18 := HeaderFiledA.filed.
Local Notation room18 := Q.room18.
Local Notation mNT18 := Q.mNT18.
Local Notation nt_post18 := (Q.nt_post18 LR HP AI HeaderFiledA.filed 1).
Theorem note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hn hb pe pn pc me mn mc hid k rcv : Z)
      (t0 t1 t2 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> N18 F FB RNG d s m sv hn hb pe pn pc me mn mc hid -> room18 d0 k d -> 0 <= k -> k+1<=64 ->
    -2^31 <= rcv < 2^31 -> frm0 fc ->
    implMDA RNG (mNT18 hn me mn mc rcv d) s
      (fun r s' RNG' ms' => nt_post18 F FB RNG d0 k m sv hn hb pe pn pc me mn mc hid rcv (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz rcv) (wz SA18_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA18_FMT)
             (wz (hn mod 256 + -64)) (wz me) (wz mn) (wz mc) (wz rcv) a7 (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB)
             t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

Proof.
 intros F FB R d0 d s m sv hn hb pe pn pc me mn mc hid k r t0 t1 t2 a7 t3 t4 t5 t6 fr fc
 (ok & top & bk & len & reserved) (P & c & frames & vm & cast & pin & re & rn & rx & fp & inv & ((lo & mid & df) & c72 & c80 & c112) & fk)
 (room & gz & mf & di) k0 kroom rr f0.
 destruct (ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & free0 & free3 & _).
 pose proof ok as (aligned & _). assert (sp16:ac_s1 F mod 16=0) by (unfold SA_DS_FRAME in top;Z.div_mod_to_equations;lia).
 pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
 pose proof room as ((_ & _ & ob0) & _). unfold ARM_OUT_MAX, ARM_NOTES_MAX in ob0.
 assert (bytes:d_out_bytes d+239<2^63) by lia.
 pose proof (HeaderFiledA.forget _ _ _ _ _ _ _ cast inv) as normal.
 assert (apart:FB+1024<=V_A F \/ V_A F+SA_V_SIZE<=FB).
 { destruct (proj1 (A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) normal) as (LA & LBL & er & opened).
   exact (proj2 (ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c LA LBL er ok opened)). }
 assert (call:A_nsiteS.note_siteA_stmt P HP AI) by (apply A_nsiteA.note_siteA;first [exact frames|exact vm|CoreCallsA.operation_runtime|CoreCallsA.operation_cell]).
 change (hn mod 256 + -64) with (hn mod 256 -64). rewrite S_A18_H.wb_eq18.
 set (wb:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF hn). pose proof (S_A18_H.wb_range18 hn) as rw. fold wb in rw.
 set (line:=S_A18_H.hdr_line18 wb me mn mc r).
 unfold arm_regsSA, Q.mNT18. eapply ImplAKit.implMDA_mono.
 { eapply (call (arm_ctxA F FB) R d s m c ZF_inf_header_wb line
    [PA_i wb;PA_u me;PA_u mn;PA_u mc;PA_i r] SA18_FMT (ac_s1 F) []);
   [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
   - change (ac_sp F-ARM_STACK_A+A_nsiteS.NOTE_STACK_A<=ac_s1 F). unfold SA_DS_FRAME in top. unfold ARM_STACK_A,A_nsiteS.NOTE_STACK_A;lia.
   - change (ac_s1 F+8*0<=ac_sp F-32). unfold SA_DS_FRAME in top;lia.
   - cbn [u64s]. apply bytes_at_nil. pose proof ok as (_ & alo & floor & ceil & hi & _). pose proof (@ATOP_lo rc). unfold ARM_STACK_A,SA_DS_FRAME in *;lia.
   - vm_compute;reflexivity.
   - cbn [A_nsiteS.args_staticA app]. split;[apply SA_A15_lib.arg_i_ofSA;lia|]. split;[apply SA_A15_lib.arg_u_ofSA;lia|].
     split;[apply SA_A15_lib.arg_u_ofSA;lia|]. split;[apply SA_A15_lib.arg_u_ofSA;lia|]. split;[apply SA_A15_lib.arg_i_ofSA;lia|exact I].
   - apply S_A18_H.zline_inf_header18;lia.
   - vm_compute;reflexivity.
   - apply S_A18_H.hdr_line18_len.
   - apply S_A18_H.hdr_line18_bytes. }
 intros [u d'] s' R' ms (grown & post). unfold A_nsiteS.note_postA in post;cbn [snd] in post.
 destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fc' & m' & -> & f0' & -> & inv' & pr & mu & mono & same).
 unfold Q.nt_post18. split;[exact grown|]. exists y10,fc',m'. split.
 { unfold Q.ret18. rewrite (MState.ret_pc_even SA18_RET_NOTE) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
 split;[exact f0'|]. destruct (SA_A05_proof_3.tune_frames05 AI F FB lo mid sv m m' apart pr same df fk) as (df' & fk').
 assert (cell:forall off w,0<=off -> rw_cells psegsAS m (ac_s1 F+off) [C8 w] -> rw_cells psegsAS m' (ac_s1 F+off) [C8 w]).
 { intros off w low old. eapply A_hinsPfA.rw_cells_agreeA;[exact old|]. pose proof (rw_cells_bound _ _ _ _ old) as bounds. intros x hx;apply same;lia. }
 assert (fp':fpA (arm_ctxA F FB) R') by (eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
 assert (frame:Q.frame18 F FB sv (wz pn) (wz pe) (wz hn) m').
 { split;[exists lo,mid;exact df'|]. split;[apply cell;[lia|exact c72]|]. split;[apply cell;[lia|exact c80]|apply cell;[lia|exact c112]]. }
 split.
 - exists P. eexists. split;[exact frames|]. split;[exact vm|]. split;[exact cast|]. split;[unfold HeaderFiledA.complete,A_nsiteS.vnote_dA in *;cbv zeta;destruct (d_terse d);[exact pin|destruct (_ <? _);exact pin]|].
   exact (conj re (conj rn (conj rx (conj fp' (conj inv' (conj frame fk')))))).
 - split.
   + exists (wz hn). eexists. exists (wz pn),(wz pe). pose proof (HeaderFiledA.forget _ _ _ _ _ _ _ cast inv') as clean.
     destruct (proj1 (A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) clean) as (LA & LBL & er & opened).
     pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _ & _ & _ & _ & _ & _ & global & _).
     exact (conj fp' (conj clean (conj frame (conj fk' (conj mi global))))).
   + split;[eapply ArmFrameKitSA.presFA_weakenSA;[|exact pr];intros a h;right;exact h|].
     pose proof (S_A18_H.hdr_line18_len wb me mn mc r) as ll. split;[exact room|]. split;[exact gz|]. split.
     * apply (ArmKitPA.mf_transA k 1 _ d);[exact mf| |lia|lia]. apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 ll)|exact (ModelFrameA.mf_pcfeA _ _ _ mf)].
     * apply ModelFrameA.vnote_dA_dinvA;[exact (proj2 ll)|exact bytes|exact di].
Qed.
End Site.
