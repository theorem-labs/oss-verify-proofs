(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateHandleCopyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameKitSA InitCallerFrames14A StreamAreaA AFpZoneSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateAllocationModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require NewStreamStateA ZGrantKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverStackOperationA DriverSyncUnwindA.
Import ListNotations. Local Open Scope Z_scope.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateAllocationA.
Module Copy := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateHandleCopyA.
Module M := MutateAllocationModel.
Local Notation wz := (Z_to_bv 64).
Section Granted.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition state F FB sv R d0 dy s m0 mz c bit mode bs n off len mask raw_mask Rz tab p A la lb er :=
  let wanted:=M.requested mode off n in
  let dz:=FilingModel.grant dy p (16+wanted) in
  let copy:=firstn (Z.to_nat wanted) bs in
  Alloc.base resv F FB sv R d0 m0 /\ Alloc.facts resv d0 dy bit mode bs n off len mask /\
  0<=raw_mask<256 /\ mask=(Z.to_N raw_mask mod 255)%N /\ 1<=wanted<=65536 /\ zlength copy=wanted /\
  fpA F Rz /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R Rz /\
  dinv dz /\ ArmKitPA.mfSA 0 d0 dz /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo (Copy.fixed tab) HP AI (arm_ctxA F FB) Rz dz s mz c ((p,A,16+wanted)::la) lb er /\
  Copy.fixed tab mz dy (pws c) la lb /\
  Alloc.Frame.frame F FB sv mz (wz n) /\ dfkA FB mz /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mz.
Definition tree bit mode bs n off len mask dz :=
  M.copy_result resv bit mode bs n off len mask (Some (firstn (Z.to_nat (M.requested mode off n)) bs)) dz.
Definition remaining := forall F FB sv R d0 dy s m0 mz c bit mode bs n off len mask pv raw_mask Rz tab p A la lb er
   t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc junk,
   state F FB sv R d0 dy s m0 mz c bit mode bs n off len mask raw_mask Rz tab p A la lb er ->
   Copy.source la pv (firstn (Z.to_nat (M.requested mode off n)) bs) mz -> 0<pv<2^64 ->
   Alloc.saved F mz bit mode pv n len mask -> rw_cells psegsAS mz (A+16) [CB (Z.to_nat (M.requested mode off n)) junk] -> frm0 fc ->
   implMDA Rz (tree bit mode bs n off len mask (FilingModel.grant dy p (16+M.requested mode off n))) s
     (Alloc.final F FB R d0 m0 sv)
     (MS (mkR (wz Alloc.returned) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
       (wz (A+16)) a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) (wz n) (wz len) (wz (off mod n)) (wz (M.requested mode off n)) (wz (Z.of_N mode)) (wz SHB)
       t3 t4 t5 t6) fr (wz Alloc.returned) fc None mz (seg_rom psegsAS)).
Theorem through : remaining -> Alloc.after_grant resv true.
Proof.
  intros next F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw_mask fr fc la lb er dz sz Rz ms
    pre cap round opened grown post.
  destruct pre as (base & facts & raw & mask_value & (i & e & small & index & tag & count & hp & adr & addr & obj & _) &
    closed & frame & fake & kept & saved).
  pose proof base as (ctx & fp & _). pose proof ctx as (ok & top & block & len_sv & _).
  pose proof facts as (_ & mf & valid & size & _ & positive & off_range & _).
  pose proof (M.bounds mode off n off_range ltac:(lia)) as [_ length_bounds].
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  set (wanted:=M.requested mode off n) in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le (ac_L F) R Rz grown) as growth.
  assert (fpz:fpA F Rz) by (change (fpA (arm_ctxA F FB) Rz);eapply AFpZoneSA.fpA_fpk_minvc;[exact site|exact closed|exact growth|exact fp]).
  unfold Alloc.Grant.post in post. rewrite Z.sub_0_r in post.
  destruct post as (y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mz & -> & common & hull & step).
  cbn [fst snd] in step. destruct step as (p & A & -> & -> & blk & live & vat & rel & wf & chain & scratch & heap & orig & fresh & _).
  destruct orig as (tab & old).
  set (cz:=set_arena cx A (mv_live cx+(16+wanted))).
  set (dg:=FilingModel.grant dy p (16+wanted)).
  assert (current:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo (Copy.fixed tab) HP AI (arm_ctxA F FB) Rz dg sz mz cz ((p,A,16+wanted)::la) lb er).
  { eapply (NewStreamStateA.close (arm_ctxA F FB) dy s sz R Rz mx mz cx la lb er (ac_s1 F) site opened grown hull common);
      first [exact vat|exact rel|exact wf|exact chain|exact scratch|exact heap|solve [intro H;exact H]|reflexivity|idtac].
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_arenaA _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsAH_full tab));[reflexivity|reflexivity|reflexivity|reflexivity|exact old]. }
  assert (validz:dinv dg) by (eapply ZGrantKitSA.zgrantSA_dinv;[exact valid|lia|exact live]).
  assert (mfg:ArmKitPA.mfSA 0 d0 dg).
  { eapply (ArmKitPA.mf_transA 0 0 d0 dy);[exact mf|apply FilingModel.granted;exact (proj1 (proj2 (vw_cur _ (di_wf _ valid))))|lia|lia]. }
  assert (payload:Copy.source la pv (firstn (Z.to_nat wanted) bs) mz).
  { eapply (Copy.selected tab mz dy (pws cx) la lb i e bit pv bs wanted);first [exact old|eassumption|lia]. }
  pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
  assert (retain:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.InitCallerFrames14A.above F mx mz)
    by (intros B cs low high cell;now apply above).
  destruct (Alloc.Frame.pack _ _ _ _ _ frame) as (lo & mid & df).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.InitCallerFrames14A.keep F FB R dy s mx mz cx la lb er lo mid sv LR
    ok top block len_sv opened retain pres df fake) as (dfz & fakez & keptz).
  pose proof (Alloc.C.presFA_trans23 AI _ _ _ _ _ kept keptz) as kept0.
  pose proof (Alloc.C.hn_num23 resv F FB sv ctx) as (_ & upper & _).
  pose proof ok as (_ & low & dep & height & limit & _). pose proof (@ATOP_hi rc).
  unfold SA_DS_FRAME in top.
  assert (framez:Alloc.Frame.frame F FB sv mz (wz n)).
  { destruct (Alloc.Frame.open_frame _ _ _ _ (ex_intro _ lo (ex_intro _ mid dfz))) as (w & a & j & pre' & _ & tail).
    destruct frame as (_ & _ & _ & v & _). exists a,j;split;[exact pre'|]. split;[|exact tail].
    apply retain;[lia|cbn [cells_size csize Nat.add];lia|exact v]. }
  assert (savedz:Alloc.saved F mz bit mode pv n len mask).
  { destruct saved as (v1 & v2 & v3 & v4). unfold Alloc.saved. do 3 (split;[eapply retain;[lia|cbn [cells_size csize Nat.add];lia|assumption]|]).
    eapply retain;[lia|cbn [cells_size csize Nat.add];lia|assumption]. }
  assert (length_copy:zlength (firstn (Z.to_nat wanted) bs)=wanted).
  { unfold zlength in *. rewrite firstn_length. rewrite Nat.min_l by lia. lia. }
  replace (ret_pc (wz Alloc.returned)) with (wz Alloc.returned) by (apply bv_eq;vm_compute;reflexivity).
  eapply (next F FB sv R d0 dy sz m0 mz cz bit mode bs n off len mask pv raw_mask Rz tab p A la lb er);
    first [exact payload|exact adr|exact savedz|exact fresh|exact round|idtac].
  unfold state. fold wanted dg. split;[exact base|]. split;[exact facts|]. split;[exact raw|].
  split;[exact mask_value|]. split;[lia|]. split;[exact length_copy|].
  exact (conj fpz (conj growth (conj validz (conj mfg (conj current (conj old (conj framez (conj fakez kept0)))))))).
Qed.
End Granted.
