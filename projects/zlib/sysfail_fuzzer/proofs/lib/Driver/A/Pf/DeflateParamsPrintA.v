(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsOutputA DeflateParamsBoundA
  CoreCallsA DictionaryOutput7A BufferSourceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA A_nsiteS A_minvA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A04_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflateParamsBodyA.
Module Output:=DeflateParamsOutputA.
Section Print.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx04 := (Q.ctx04 resv).
#[local] Abbreviation OPB04 := DeflateParamsBoundA.bounded.
#[local] Abbreviation room04 := Q.room04.
#[local] Abbreviation nt_post04 := (Q.nt_post04 AI OPB04).
Theorem note : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (outl : list Z) (w40 w56 rcw : word) (k lvl stg rcv pend bits : Z)
      (t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits) -> room04 d0 k d ->
    0 <= k <= 61 -> -1 <= lvl <= 9 -> 0 <= stg <= 4 -> - 2 ^ 31 <= rcv < 2 ^ 31 -> 0 <= pend < 2 ^ 32 ->
    - 2 ^ 31 <= bits < 2 ^ 31 -> frm0 fc ->
    implMDA RNG (znote psa_so set_so_psa (SU_A04_H.dparams_line4U lvl stg rcv pend bits) d) s
      (fun r s' RNG' ms' => nt_post04 F FB RNG d0 d m sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits) rcw s7 s8 s9
                              s10 s11 SA4_RET_NOTE k (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_RET_NOTE) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA4_FMT) (wz lvl)
             (wz stg) (wz rcv) (sx32 (wz pend)) (wz bits) a7 (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).
Proof.
 intros F FB R d0 d s m sv hw slot pv so oc outl w40 w56 rcw k level strategy rcval pend bits
   t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
   ctx (c & z & ds & n & old & held & ptr & out & global & cap & size & curs & bytes & saved & typed) room kr lr sr rr pr br f0.
 pose proof ctx as (ok & top & fake & _). pose proof old as (fp & inv & _).
 destruct (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 destruct (DictionaryOutput7A.stack F ok top) as (depth & floor & align & stack).
 destruct (Output.room d0 k d room kr) as (pc & output).
 set (line:=SU_A04_H.dparams_line4U level strategy rcval pend bits).
 pose proof (SU_A04_H.dparams_line4U_len level strategy rcval pend bits) as lb.
 unfold arm_regsSA. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
 { eapply (CoreCallsA.note_call (arm_ctxA F FB) R d s m c ZF_def_params_lvl line
     [PA_i level;PA_i strategy;PA_i rcval;PA_u pend;PA_i bits] SA4_FMT (ac_s1 F) []);
    [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|change (ac_s1 F+8*0<=ac_sp F-32);lia|exact align|
     apply bytes_at_nil;exact stack|vm_compute;reflexivity| | |vm_compute;reflexivity|exact lb|apply SU_A04_H.dparams_line4U_bytes|exact output|exact f0].
   - cbn [A_nsiteS.args_staticA app].
     split;[apply SU_A15_lib.arg_i_ofSU;lia|]. split;[apply SU_A15_lib.arg_i_ofSU;lia|]. split;[apply SU_A15_lib.arg_i_ofSU;lia|].
     split;[split;[exact pr|rewrite SU_A04_H.sx32_lit32U4;apply Z.mod_small;lia]|]. split;[apply SU_A15_lib.arg_i_ofSU;lia|exact I].
   - apply SU_A04_H.zline_dparams4U;lia. }
 intros r sx Rx ms (grow & msg).
 eapply (Output.after resv F FB R d0 d s m c sv hw slot pv so oc outl w40 w56 (wz pend) (wz bits) rcw s7 s8 s9 s10 s11 SA4_RET_NOTE k line r sx Rx ms z ds n);
   try eassumption;[unfold line;lia|apply bv_eq;vm_compute;reflexivity].
Qed.
Theorem report : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hw : word) (slot : N) (pv so : Z) (oc : N) (o : Z) (os : list Z) (w40 w56 p q rcw : word) (k rcv sor : Z)
      (t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> OPB04 F FB RNG d s m sv hw slot pv so oc (o :: os) w40 w56 p q -> room04 d0 k d -> 0 <= k <= 61 ->
    - 2 ^ 31 <= rcv < 2 ^ 31 -> zlength (o :: os) <= Z.of_N oc -> rw_cells psegsAS m SA4_SCOUT [C8 (wz sor)] ->
    frm0 fc ->
    implMDA RNG (zreport psa_so set_so_psa (DslBytes.s "  out"%string) rcv (o :: os) d) s
      (fun r s' RNG' ms' => nt_post04 F FB RNG d0 d m sv hw slot pv so oc (o :: os) w40 w56 p q rcw s7 s8 s9 s10 s11
                              SA4_MSG k (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz SA4_MSG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz SA4_RFMT) (wz rcv)
             (wz sor) (wz (zlength (o :: os))) a5 a6 a7 (wz pv) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)).
Proof.
 intros F FB R d0 d s m sv hw slot pv so oc o os w40 w56 p q rcw k rcv sor t0 t1 t2 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
     ctx (c & z & ds & n & old & held & ptr & out & global & cap & size & curs & buf & saved & typed) room kr rr bl saved_sor f0.
 pose proof (A_hinsPfA.rw_cells_C8_eqHA m SA4_SCOUT _ _ saved_sor global) as address.
 pose proof ctx as (ok & top & fake & _). pose proof old as (fp & inv & _).
 destruct (ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
 destruct (DictionaryOutput7A.stack F ok top) as (depth & floor & align & stack).
 destruct (Output.room d0 k d room kr) as (pc & output). set (bs:=o::os) in *.
 assert (nonneg:0<=zlength bs<=16384) by (change (oc<=16384)%N in cap;lia).
 destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lbl & er & opened).
 pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
 set (source:=BufferSourceA.Output so).
 pose proof (BufferSourceA.find (arm_ctxA F FB) R s m la lbl source d (conj out global) scratch heap) as member.
 pose proof (BufferSourceA.bounds (arm_ctxA F FB) R s m la lbl source heap member) as limits.
 change (0<=so /\ so+16384<=ATOP) in limits.
 assert (gs:glob_shzSA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;tauto).
 assert (regs:0<zlength bs -> shz psegsAS m so (zlength bs) /\ ExecF.rng R so (zlength bs) /\
   ExecF.rng R (shadow_of so) (Z.of_nat (nshz so (zlength bs)))).
 { intro pos. destruct (BufferSourceA.regions (arm_ctxA F FB) R s m la lbl source (zlength bs) member heap fp gs (conj pos (proj2 nonneg))) as (shz & win & r & sh).
   split;[exact shz|]. split;[exact r|]. change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng R so (zlength bs)) in sh. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng in sh.
   eapply ExecF.rng_sub';[exact sh|]. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB.
   rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
 assert (contents:bytes_at psegsAS m so (to_bytes bs)).
 { pose proof (rw_cells_bytes_at _ _ _ _ buf) as b. cbn [cells_bytes cbytes app] in b;now rewrite app_nil_r in b. }
 pose proof (@ATOP_hi rc). pose proof ok as (_ & stackfloor & _).
 set (line:=firstn 239 (report_line (DslBytes.s "  out"%string) rcv bs)).
 unfold arm_regsSA;rewrite address. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
 { eapply (CoreCallsA.report_call (arm_ctxA F FB) R d s m c (DslBytes.s "  out"%string) bs SA4_RFMT so rcv (ac_s1 F));
    [exact site|exact fp|exact inv|exact free0|exact free3|exact depth|exact floor|exact align|vm_compute;reflexivity|vm_compute;lia|lia|
     exact typed|exact contents|lia|lia|lia|left;change (so+zlength bs<=ac_lo F);lia|
     intros pos;exact (proj1 (proj2 (regs pos)))|intros pos;exact (proj2 (proj2 (regs pos)))|intros pos;exact (proj1 (regs pos))|exact output|exact f0]. }
 intros r sx Rx ms (grow & msg).
 eapply (Output.after resv F FB R d0 d s m c sv hw slot pv so oc bs w40 w56 p q rcw s7 s8 s9 s10 s11 SA4_MSG k line r sx Rx ms z ds n);
   try eassumption;[unfold line,zlength;rewrite length_firstn;lia|apply bv_eq;vm_compute;reflexivity].
Qed.
End Print.
