(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_nsiteA ArmNoteRetSA ArmFrameKitSA A_hinsPfA AFpZoneSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU DriverAstrInflateBackFrameAU DriverAstrInflateBackLocalStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module B := DriverAstrInflateBackFrameAU.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := L.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section NoteCall.
Context {rc:runConstT}.
Lemma native : Note.note_siteA_stmt LR HP AI.
Proof. exact DriverAstrCallsAU.note. Qed.
Variables (F:actxA) (fb:Z) (sv:list word) (cl:list cell) (tag:Z).
Hypotheses (ctx:actx_okA F) (top:ac_sp F=ac_s1 F+SAU_DS_FRAME)
 (block:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)).
Variables (ra t0 t1 t2 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Local Abbreviation G := (arm_ctxA F fb).
Local Abbreviation sp := (ac_s1 F).
Local Abbreviation regs u v k a0 a1 a2 a3 a4 a5 a6 a7 h i j l :=
  (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) u v k x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 h i j l).
Definition post R d m c line (r:unit*DS) (s':PStateA) (R':footprint) ms :=
 let d':=Note.vnote_dA true line d in
 let c':=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)) in
 P.fpk (ac_L F) R R' /\ snd r=d' /\ dinv d' /\ ArmKitPA.mfSA 1 d d' /\
 exists u v k a0 a1 a2 a3 a4 a5 a6 a7 h i j l fr' fc' mx,
   ms=MS (regs u v k a0 a1 a2 a3 a4 a5 a6 a7 h i j l) fr' (ret_pc ra) fc' None mx (seg_rom psegsAUS) /\
   frm0 fc' /\ B.frame F fb R' d' s' mx c' sv cl tag /\ presFA AI G (winVA G) m mx.
Theorem call R d s m c addr fmt line args :
 B.frame F fb R d s m c sv cl tag -> cells_size cl=192%nat -> dinv d ->
 Note.fmt_staticA addr fmt=true -> Note.args_staticA [x12;x13;x14;x15;x16;x17] args ->
 renders fmt args line -> Note.PL.fp_calls (length fmt) fmt args=[] -> 1<=zlength line<=239 ->
 Forall (fun ch=>0<=ch<256) line -> d_out_bytes d+239<2^63 -> frm0 fc ->
 implMDA R (znote psa_so set_so_psa line d) s (post R d m c line)
   (MS (regs t0 t1 t2 (wz (V_A F)) (wz addr) x12 x13 x14 x15 x16 x17 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
 intros slot size di fmt_ok args_ok render fp_calls limit bytes room f0.
 pose proof slot as (fp & inv & (lo & mid & real) & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F fb ctx block) as (site & free0 & free3 & _).
 pose proof ctx as (aligned & floor & depth & height & ceiling & _). pose proof (@ATOP_lo rc) as bottom.
 unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (native G R d s m c fmt line args addr sp []);
    [exact site|exact fp|exact inv|exact free0|exact free3| | | | |exact fmt_ok|exact args_ok|exact render|exact fp_calls|exact limit|exact bytes|exact room|exact f0].
   + change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp);unfold ARM_STACK_A,Note.NOTE_STACK_A;lia.
   + change (sp+8*0<=ac_sp F-32);lia.
   + Z.div_mod_to_equations;lia.
   + apply Mem.bytes_at_nil;lia.
 - intros r s' R' ms' (grow & u & v & k & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & h & i & j & l & fr' & fc' & mx & -> & f0' & ret & inv' & keep & _ & _ & above).
   unfold post. cbv zeta. rewrite ret in inv'.
   pose proof (vw_cur _ (di_wf _ di)) as cur.
   assert (di':dinv (Note.vnote_dA true line d)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.dinv_vnoteA;[lia|exact room|exact di]).
   assert (budget:ArmKitPA.mfSA 1 d (Note.vnote_dA true line d)) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmNoteRetSA.mf_vnoteA;lia).
   assert (fp':fpA F R') by (change (fpA G R');eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grow|exact fp]).
   assert (frame':dframeA F fb lo mid sv mx).
   { unfold dframeA in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact real|].
     intros a bounds. pose proof (proj2 real) as (_ & fits & _). apply above;lia. }
   split;[exact grow|]. split;[exact ret|]. split;[exact di'|]. split;[exact budget|].
   exists u,v,k,a0,a1,a2,a3,a4,a5,a6,a7,h,i,j,l,fr',fc',mx.
   split;[reflexivity|]. split;[exact f0'|]. split;[|exact keep].
   eapply (DriverAstrInflateBackLocalStateAU.vm_frame F fb ctx block R R' d _ s s' m mx c _ sv cl tag);
      [exact size|exact slot|exact fp'|exact inv'|now exists lo,mid|exact keep].
Qed.
End NoteCall.
