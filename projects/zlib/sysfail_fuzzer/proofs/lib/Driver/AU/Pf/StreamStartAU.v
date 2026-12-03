(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamFieldAU StreamHeadAU StreamLocalsAU SerializerGeometryAU SerializerStateAU SerializerScalarsAU SerializerSetupAU DescriptorLocalsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU A_serU32A ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
Module St:=SerializerStateAU.
Module Ge:=SerializerGeometryAU.
Module Sc:=SerializerScalarsAU.
Module Wk:=StreamHeadAU.
Module Loc:=StreamLocalsAU.
Section Entry.
Context {rc:runConstT}.
Variables (AI:AMalloc_iface.AMallocIface) (L:ABase.alayout) (st:AsanCtrl.astate) (LB:list ABase.ablock)
  (R:footprint) (SPF f S lo W:Z) (md:word->option byte) (hdr:word) (sav:list cell)
  (FR:bvmap 5 word)(fc:bv 32)(gp:word)(pv n:Z).
Let sp:=SPF + -160. Let q:=shadow_of f. Let BL:=fb f::LB.
Let frame:=St.frame AI L st LB R SPF f S lo W md hdr sav.
Hypothesis HSM:FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Hypothesis FREL:FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Hypothesis FLAG:FrameFlagA.fake_flag_a AI.
Hypothesis NS:Z.of_nat(cells_size sav)=104. Hypothesis AL:f mod 64=0.
Hypothesis GE:Ge.geom SPF f S lo W. Hypothesis PROT:Ge.protect L LB SPF f S lo.
Hypothesis RP:rng R f 512. Hypothesis RQ:rng R q 64.
Hypothesis PTR:0<pv<2^64. Hypothesis PA:pv mod 8=0.
Local Ltac numeric := pose proof GE as nums;unfold Ge.geom,ser_gz_kind_SAU.gz_geom_data in nums;try unfold sp,q in *;cbn [disjoint_from fst snd app cells_size csize Nat.add] in *;lia.
Local Ltac ranges := repeat (apply Forall_cons;[unfold Ge.ranges;cbn [fst snd];numeric|]);apply Forall_nil.
Local Ltac apart := cbn [disjoint_from fst snd app cells_size csize Nat.add];numeric.
Local Ltac sep_slots := intros k D;cbn [In] in D;repeat destruct D as [<-|D];try contradiction;split;apart.
Local Ltac available d k b w sh store :=
  destruct (Loc.initial md SPF f d k store ltac:(cbn [In];tauto)) as (b & w & sh & ? & ? & ?).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s10 t3 t4 t5 t6:word).
Lemma inflate d : SerializerSetupAU.storage md SPF f d -> frame [] md ->
 evtF psegsAUS R (fun ms => exists r1 y5 y6 y7 v1 v2 v3 v4 v5 v6 v7 y28 y29 y30 y31 m,
  ms=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) (wz (f+176)) s8 (wz f) s10 (wz S) pv (wz (StreamFieldAU.address (StreamFieldAU.origin false))) r1 y5 y6 y7 (wz 0) v1 v2 v3 v4 v5 v6 v7 (wz n) y28 y29 y30 y31 m /\
  frame ([73]++DslState.ser_u32 n) m /\ Loc.live false f m 0 0 0) (MS (mkR ra (wz (sp)) gp (wz (RATP_A)) t0 t1 t2 (wz (SPF)) (wz (sp)) (wz (5)) a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) (wz (S)) (wz (pv)) (wz (n)) (wz (3)) s8 (wz (f)) s10 (wz (SHB)) t3 t4 t5 t6) FR (wz A_serfrSAU.A_SER_DISP) fc None md (seg_rom psegsAUS)).
Proof.
 intros STORE FR0. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR0) as PRE.
 pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CS & _ & RI & _).
 available d 22 b22 w22 x22 STORE.
 available d 12 b12 w12 x12 STORE.
 eapply evtF_cut;[eapply Wk.inflate_dispatch;eassumption|]. intros ms (j & ->).
 eapply evtF_cut;[eapply Wk.inflate_locals;first [eassumption|numeric]|].
 intros ms (m1 & -> & MU1 & WM1 & MI1 & SH22 & V22 & TAGSH & TAGDATA).
 assert (FR1 : frame [] m1) by (eapply St.raw with (s:=@nil Z);first [eassumption|eapply DescriptorLocalsAU.scells_preserved; [exact CS|exact MU1|exact WM1|apart]|ranges]).
 assert (LC1 : Loc.live false f m1 0 0 0) by (unfold Loc.live,Loc.asan_cell;cbn;tauto).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR1) as PR1.
 assert (EQ:shadow_of (f+96)=q+12) by (unfold q;rewrite !ShzArithA.shadow_of_div;clear -AL;Z.div_mod_to_equations;lia).
 eapply evtF_cut.
 { eapply (Sc.byte AI L st BL R S sp lo W) with (b:=Z_to_bv 8 73); first [exact PR1|rewrite EQ;exact TAGSH|exact TAGDATA|solve [numeric]|eapply rng_sub;[exact RP|lia|lia]|rewrite EQ;eapply rng_sub;[exact RQ|lia|lia]|clear -AL;Z.div_mod_to_equations;lia]. }
 intros ms (r1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & y28 & y29 & y30 & y31 & m2 & -> & CS2 & MU2 & WM2 & MI2).
 rewrite ret_pc_even by (vm_compute;easy).
 assert (TAG2 : rw_cells psegsAUS m2 (q+12) [C1(Z_to_bv 8 1)]) by (eapply rw_cells_transport;[exact TAGSH|exact MU2|exact WM2|apart]).
 assert (FR2 : frame [73] m2) by (eapply St.raw;first [exact FR1|exact CS2|eassumption|ranges]).
 assert (LC2 : Loc.live false f m2 0 0 0) by (eapply Loc.through_munch;[exact LC1|exact MU2|exact WM2|sep_slots]).
 eapply evtF_cut;[eapply Wk.inflate_number;first [eassumption|numeric]|].
 intros ms (m3 & -> & MU3 & WM3 & MI3 & _).
 assert (FR3 : frame [73] m3) by (eapply St.raw;first [exact FR2|eapply DescriptorLocalsAU.scells_preserved;[exact CS2|exact MU3|exact WM3|apart]|eassumption|ranges]).
 assert (LC3 : Loc.live false f m3 0 0 0) by (eapply Loc.through_munch;[exact LC2|exact MU3|exact WM3|sep_slots]).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR3) as PR3.
 eapply evtF_cut;[eapply (Sc.u32 AI HSM FREL FLAG L st BL R S sp lo W);exact PR3|].
 intros ms (r1' & b0 & b1 & b2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & b3 & b4 & b5 & b6 & m4 & -> & PR4 & MU4 & WM4 & FK4).
 rewrite ret_pc_even by (vm_compute;easy).
 rewrite U_serkitSU.ld_loSU in PR4.
 eapply evtF_cut;[eapply Wk.inflate_aligned;[exact PTR|exact PA]|]. intros ms ->.
 apply evtF_done. exists r1',b0,b1,b2,u1,u2,u3,u4,u5,u6,u7,b3,b4,b5,b6,m4. split;[reflexivity|].
 split;[eapply St.child_step; eassumption|eapply Loc.through_call; eassumption].
Qed.
Lemma deflate d : SerializerSetupAU.storage md SPF f d -> frame [] md ->
 evtF psegsAUS R (fun ms => exists r1 y5 y6 y7 v1 v2 v3 v4 v5 v6 v7 y28 y29 y30 y31 m,
  ms=StreamFieldAU.cpu FR fc (wz sp) gp (wz RATP_A) (wz SPF) (wz sp) (wz q) (wz f) (wz (f+160)) (wz (f+144)) (wz f) (wz (f+128)) (wz S) pv (wz (StreamFieldAU.address (StreamFieldAU.origin true))) r1 y5 y6 y7 (wz 0) v1 v2 v3 v4 v5 v6 v7 (wz n) y28 y29 y30 y31 m /\
  frame ([68]++DslState.ser_u32 n) m /\ Loc.live true f m 0 0 0) (MS (mkR ra (wz (sp)) gp (wz (RATP_A)) t0 t1 t2 (wz (SPF)) (wz (sp)) (wz (5)) a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) (wz (S)) (wz (pv)) (wz (n)) (wz (2)) s8 (wz (f)) s10 (wz (SHB)) t3 t4 t5 t6) FR (wz A_serfrSAU.A_SER_DISP) fc None md (seg_rom psegsAUS)).
Proof.
 intros STORE FR0. pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR0) as PRE.
 pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CS & _ & RI & _).
 available d 16 b16 w16 x16 STORE.
 available d 18 b18 w18 x18 STORE.
 available d 20 b20 w20 x20 STORE.
 available d 14 b14 w14 x14 STORE.
 eapply evtF_cut;[eapply Wk.deflate_dispatch;eassumption|]. intros ms (j & ->).
 eapply evtF_cut;[eapply Wk.deflate_locals;first [eassumption|numeric]|].
 intros ms (m1 & -> & MU1 & WM1 & MI1 & SH16 & V16 & SH18 & V18 & SH20 & V20 & TAGSH & TAGDATA).
 assert (FR1 : frame [] m1) by (eapply St.raw with (s:=@nil Z);first [eassumption|eapply DescriptorLocalsAU.scells_preserved; [exact CS|exact MU1|exact WM1|apart]|ranges]).
 assert (LC1 : Loc.live true f m1 0 0 0) by (unfold Loc.live,Loc.asan_cell;cbn;tauto).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR1) as PR1.
 assert (EQ:shadow_of (f+112)=q+14) by (unfold q;rewrite !ShzArithA.shadow_of_div;clear -AL;Z.div_mod_to_equations;lia).
 eapply evtF_cut.
 { eapply (Sc.byte AI L st BL R S sp lo W) with (b:=Z_to_bv 8 68); first [exact PR1|rewrite EQ;exact TAGSH|exact TAGDATA|solve [numeric]|eapply rng_sub;[exact RP|lia|lia]|rewrite EQ;eapply rng_sub;[exact RQ|lia|lia]|clear -AL;Z.div_mod_to_equations;lia]. }
 intros ms (r1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & y28 & y29 & y30 & y31 & m2 & -> & CS2 & MU2 & WM2 & MI2).
 rewrite ret_pc_even by (vm_compute;easy).
 assert (TAG2 : rw_cells psegsAUS m2 (q+14) [C1(Z_to_bv 8 1)]) by (eapply rw_cells_transport;[exact TAGSH|exact MU2|exact WM2|apart]).
 assert (FR2 : frame [68] m2) by (eapply St.raw;first [exact FR1|exact CS2|eassumption|ranges]).
 assert (LC2 : Loc.live true f m2 0 0 0) by (eapply Loc.through_munch;[exact LC1|exact MU2|exact WM2|sep_slots]).
 eapply evtF_cut;[eapply Wk.deflate_number;first [eassumption|numeric]|].
 intros ms (m3 & -> & MU3 & WM3 & MI3 & _).
 assert (FR3 : frame [68] m3) by (eapply St.raw;first [exact FR2|eapply DescriptorLocalsAU.scells_preserved;[exact CS2|exact MU3|exact WM3|apart]|eassumption|ranges]).
 assert (LC3 : Loc.live true f m3 0 0 0) by (eapply Loc.through_munch;[exact LC2|exact MU3|exact WM3|sep_slots]).
 pose proof (St.scalar_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR3) as PR3.
 eapply evtF_cut;[eapply (Sc.u32 AI HSM FREL FLAG L st BL R S sp lo W);exact PR3|].
 intros ms (r1' & b0 & b1 & b2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & b3 & b4 & b5 & b6 & m4 & -> & PR4 & MU4 & WM4 & FK4).
 rewrite ret_pc_even by (vm_compute;easy).
 rewrite U_serkitSU.ld_loSU in PR4.
 eapply evtF_cut;[eapply Wk.deflate_aligned;[exact PTR|exact PA]|]. intros ms ->.
 apply evtF_done. exists r1',b0,b1,b2,u1,u2,u3,u4,u5,u6,u7,b3,b4,b5,b6,m4. split;[reflexivity|].
 split;[eapply St.child_step; eassumption|eapply Loc.through_call; eassumption].
Qed.
End Entry.
