(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Definition changes F := [(V_A F+16,V_A F+24);(ac_s1 F+104,ac_s1 F+112);(ac_s1 F-64,ac_s1 F)].
Section Frame.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(c:vmc)(la lb:list(aptrA*Z*Z))(er:word)(m mx:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Lemma preserved lo mid sv : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> MemInvAo LR HP AI G R d s m c la lb er ->
 dframeA F FB lo mid sv m -> munch (changes F) m mx -> wmono psegsAUS m mx ->
 (exists mid',dframeA F FB lo mid' sv mx) /\
 (forall off w,0<=off<=96 \/ off=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Proof.
 intros ctx top fake inv old mu mono.
 pose proof inv as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI G R s la lb m site heap) as below.
 change (V_A F+SAU_V_SIZE<=ATOP) in below. pose proof ctx as (_ & floor & depth & _).
 unfold SAU_DS_FRAME,ARM_STACK_A,SAU_V_SIZE in *. change (Frame.stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
 assert (stk:Frame.stk psegsAUS mx (ac_lo F) (ac_sp F)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA;[exact stack|lia|exact mono]).
 set (prefix:=[CB 96 lo;C8(wz FB)]).
 change (rw_cells psegsAUS m sp (prefix++[CB 16 mid]++map C8 sv)) in old.
 apply (proj1 (Startup_kit.rw_cells_app _ _ _ _ _)) in old as (base & tail).
 change (Z.of_nat(cells_size prefix)) with 104 in tail.
 apply (proj1 (Startup_kit.rw_cells_app _ _ _ _ _)) in tail as (original & saved).
 change (Z.of_nat(cells_size [CB 16 mid])) with 16 in saved. replace (sp+104+16) with (sp+120) in saved by lia.
 destruct (FreeFrameBand.stack_bytes psegsAUS mx (ac_lo F) (ac_sp F) (sp+104) 16 stk ltac:(unfold sp in *;lia) ltac:(unfold sp in *;lia)) as (new & middle).
 split.
 - exists new. change (rw_cells psegsAUS mx sp (prefix++[CB 16 new]++map C8 sv)).
   apply (proj2 (Startup_kit.rw_cells_app _ _ _ _ _));split.
   + eapply rw_cells_transport;[exact base|exact mu|exact mono|]. change (Z.of_nat(cells_size prefix)) with 104.
     cbn [changes disjoint_from]. unfold sp in *;repeat split;first [left;lia|right;lia|exact I].
   + change (Z.of_nat(cells_size prefix)) with 104. apply (proj2 (Startup_kit.rw_cells_app _ _ _ _ _));split;[exact middle|].
     change (Z.of_nat(cells_size [CB 16 new])) with 16. replace (sp+104+16) with (sp+120) by lia.
     eapply rw_cells_transport;[exact saved|exact mu|exact mono|]. cbn [changes disjoint_from];unfold sp in *;repeat split;first [right;lia|exact I].
 - intros off w range cell;eapply rw_cells_transport;[exact cell|exact mu|exact mono|]. cbn [changes disjoint_from cells_size csize].
   destruct range;unfold sp in *;repeat split;first [right;lia|left;lia|exact I].
Qed.
End Frame.
