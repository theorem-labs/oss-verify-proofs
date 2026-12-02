(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderFirstAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPrefixAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderFirstAU DriverAstrDefHeaderGrantAU DriverAstrDeflateNewFrameAU HeaderHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel.
Section Allocate.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition fields_path := forall F FB R0 d0 m0 sv s8 s9 p (before:DS) c key a la lb err pv s Rx mx fr fc
 (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 let dx:=FilingModel.grant before key 96 in let cx:=set_arena c a (mv_live c+96) in let hb:=a+16 in
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> B.room13 d0 21 dx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx ->
 frm0 fc -> B.st13c LR HP AI F FB Rx dx s mx cx sv (wz(M.original p)) ->
 B.src13 dx cx (M.index p) (M.number p) (M.stream p) (M.state p) pv (wz(M.number p)) ->
 MemInvAo LR HP AI (arm_ctxA F FB) Rx dx s mx cx ((key,a,96)::la) lb err ->
 LR mx before (pws c) la lb -> arena_blocks_ofA before la ->
 rw_cells psegsAUS mx hb [CB 80 (repeat (Z_to_bv 8 0) 80)] ->
 implMDA Rx (M.Tail.hdr_fields8 (amallocD resv) psa_so set_so_psa (M.index p) (M.original p) (M.state p) (M.stream p) (M.number p) (M.rewound p) dx) s
   (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) s8 s9 fr fc (M.rewound p)
      (wz DriverAstrDefHeaderFirstAU.returned) t0 t1 t2 (wz hb) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderFirstAU.returned mx).
Lemma allocate (fields:fields_path) : DriverAstrDefHeaderArmAU.allocation_path resv.
Proof.
 intros F FB R0 d0 m0 sv s8 s9 p d s R ms ctx base_room gz kit
   (grow0 & pv & fc & m & c & (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->) & f0 & state & src & prior & room).
 pose proof ctx as (ok & top & fake & len & reserve). pose proof state as (fp & closed & ((lo & mid & df) & cell) & fk).
 destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) closed) as (la & lb & err & opened).
 pose proof opened as (_ & _ & _ & chain & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_chain_blocks_ofA m (mv_arena c) d la chain) as mapped.
 pose proof room as (_ & _ & mf & di).
 cbn [M.after_prepare]. unfold M.Tail.hdr_tail8,DslMonad.bindD.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
 - unfold DriverAstrDefHeaderClearAU.point. eapply (DriverAstrDefHeaderFirstAU.allocate resv F FB R d s m c la lb err);
     first [reflexivity|exact ok|exact top|exact fake|exact fp|exact opened|exact reserve|exact di].
 - intros [yes dx] sx Rx ms (b0 & b1 & b2 & x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & y3 & y4 & y5 & y6 & mx & -> & grow & fp' & di' & common & branch).
   cbn [fst snd] in *. pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
   pose proof ok as (_ & low & depth & height & ceil & _). unfold SAU_DS_FRAME,ARM_STACK_A in top,depth.
   assert (cells:DriverAstrDeflateNewFrameAU.above F m mx) by (intros aa cs l h val;exact (above aa cs val l h)).
   destruct (DriverAstrDeflateNewFrameAU.keep F FB R d s m mx c LR lo mid sv ok top fake len closed df fk cells pres) as (df' & fk' & keep).
   pose proof (B.presFA_trans13 AI _ _ _ _ _ prior keep) as preserved.
   pose proof (above _ _ cell ltac:(lia) ltac:(cbn;lia)) as cell'.
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ grow0 grow) as total.
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
   destruct yes;cbn [negb] in *.
   + destruct branch as (key & a & -> & -> & live & open' & original & zero).
     assert (closed':MemInvAc LR HP AI (arm_ctxA F FB) Rx (FilingModel.grant d key 96) sx mx (set_arena c a (mv_live c+96))).
     { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists ((key,a,96)::la),lb,err. }
     eapply (fields F FB R0 d0 m0 sv s8 s9 p d c key a la lb err pv sx Rx mx fr fc);
      first [exact ctx|exact kit|exact total|exact preserved|exact f0|exact src|exact open'|exact original|exact mapped|exact zero|idtac].
     * split;[exact base_room|]. split;[exact gz|]. split;[|exact di'].
       replace 21 with (21+0) by lia. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA;
         [exact mf|apply FilingModel.granted;exact (proj1 (proj2(vw_cur _ (di_wf _ di))))|lia|lia].
     * exact (conj fp' (conj closed' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk'))).
   + destruct branch as (-> & -> & open').
     apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
     unfold DriverAstrDefHeaderFirstAU.returned,SAU_DEPI. zstep. brF_f Br. zstep. try clear Br. apply ExecF.evtF_done.
     eapply (B.post13 LR HP AI F FB R0 Rx d0 d sx m0 mx sv (wz(M.original p)) (wz(ac_gp F)) (wz RATP_A) 2 21);
       [exact total| |exact f0|lia|exact preserved|exact room|lia].
     exists c. split;[exact fp'|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists la,lb,err|].
     exact (conj (conj (ex_intro _ lo (ex_intro _ mid df')) cell') fk').
Qed.
End Allocate.
