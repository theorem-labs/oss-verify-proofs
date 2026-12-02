(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamMessageCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamMessagePinA DriverAstrStreamMessageCallAU StreamMessageDataA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require note_msg_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA A_nsiteS ASpPresSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
Import ListNotations. Local Open Scope Z_scope.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Native:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module Fake:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Local Ltac number:=first [apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Section Message.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R0 R:footprint) (d0 d:DS) (s0 s:PStateA) (m0 m:mem) (c0 c:vmc).
Variables (p:aptrA) (A:Z) (LA LBL:list(aptrA*Z*Z)) (er:word) (HA:Z->option Z).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation fixed:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
Definition ordinary : MemInvAc fixed HP AI G R d s m c -> MemInvAc LR HP AI G R d s m c.
Proof.
 intros (la & lb & er' & vat & rel & wf & chain & scratch & heap & [fixed_rep buffer] & other).
 exists la,lb,er';repeat first [assumption|split;[assumption|]|split;[split;[exists HA;exact fixed_rep|exact buffer]|]].
Qed.
Lemma call z ma ra t0 t1 t2 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> Base.ablk FB (FB+1024) -> fpA F R ->
 MemInvAo fixed HP AI G R0 d0 s0 m0 c0 ((p,A,128)::LA) LBL er ->
 MemInvAc fixed HP AI G R d s m c -> d_arena d=d_arena d0 -> mv_arena c=mv_arena c0 ->
 munch (Note.noteWA G sp) m0 m -> rw_cells psegsAUS m0 (q+48) [C8(wz ma)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA (zs_msg z) ma ->
 d_out_bytes d+239<2^63 -> frm0 fc ->
 implMDA R (ZArmsGen.note_msg psa_so set_so_psa z d) s
 (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
    Note.note_postA LR HP AI G d c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.nm_lineSA z) m sp ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' R' ms')
 (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (V_A F)) (wz q) x12 x13 x14 x15 x16 x17
     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_note_msg) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake fp initial fixed_now da ca mu cell msg room f0.
 pose proof (ordinary fixed_now) as inv. destruct (arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (al & floor & depth & high & ceil & _). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamMessagePinA.after_note G sp R0 R s0 s m0 m p A LA LBL ma fixed LR d0 d c0 c er
    site ltac:(change (sp<=ac_sp F);lia) initial inv da ca cell mu) as (ch & align & pos & low & upper & zero & foot & shfoot).
 pose proof inv as (la & lb & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _ & _ & _ & _ & _ & _ & global & _).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.StreamMessageDataA.deflate m _ ma mi (proj1 global) msg) as (null & nonnull).
 eapply (DriverAstrStreamMessageCallAU.call G R d s m c z q (ma mod 2^64) sp);
     first [exact site|exact fp|exact inv|exact free0|exact free3|exact align|exact pos|exact upper|exact zero|exact foot|exact shfoot|exact null|exact nonnull|exact room|exact f0|idtac].
 - change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp);unfold ARM_STACK_A,Note.NOTE_STACK_A;lia.
 - change (sp<=ac_sp F-32);lia.
 - Z.div_mod_to_equations;lia.
 - rewrite Z_to_bv_mod64;exact ch.
 - left;exact low.
Qed.
End Message.
Lemma length_bound z : zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.nm_lineSA z)<=239.
Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.note_msg_siteSA.nm_lineSA,note_msg_siteOSU.nm_linePSU,zlength.
 destruct (zs_msg z=?MSG_NULL);[vm_compute;discriminate|rewrite length_firstn;lia].
Qed.
