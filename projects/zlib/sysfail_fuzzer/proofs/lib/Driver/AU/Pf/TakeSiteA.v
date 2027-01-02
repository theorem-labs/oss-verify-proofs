(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ProgramInputA A_take ShzArithA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Take.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(cap:Z)(old:word).
Let sp:=ac_s1 F. Let v:=V_A F. Let payload:=to_bytes(d_prog d).
Variables (ra x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)
 (fr:bvmap 5 word)(fc:bv 32).
Lemma call : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c -> 0<zlength(d_prog d) -> 0<=cap<=65536 ->
 rw_cells psegsAUS m (sp+104) [C8 old] ->
 evtFA psegsAUS R (A_take.dsl_take_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
 fr fc ra sp v (sp+104) c payload cap (ac_lo F) m)
 (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz v) (wz cap) (wz(sp+104)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
 fr (wz AddrAUS.f_dsl_take) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake fp inv positive size cell.
 destruct (ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp inv positive) as
 (vat & src & mi & pre & stk & room & high & apart & endprog & n & shb & shv & shp & vr & pr & img & sr & ir & vf & vs & pf & ps & rel & wf).
 destruct (proj1 (A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lb & er & opened).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & shstack & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI (arm_ctxA F FB) R s la lb m site heap) as vb.
 change (V_A F+SAU_V_SIZE<=ATOP) in vb. change (shz0 psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A) in shstack.
 pose proof ctx as (a32 & floor & dep & above & bound & _ & _ & ceil & _).
 pose proof fp as (rg & rsh & _). pose proof (@ATOP_lo rc) as bottom. pose proof (@ATOP_hi rc) as limit.
 unfold sp,v,payload,SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *.
 assert (sh:shz0 psegsAUS m (ac_s1 F+104) 8) by (eapply ShadowKitA.shz0_sub;[ | | | | |exact shstack];lia).
 assert (slot:rng R (ac_s1 F+104) 8) by (eapply ExecF.rng_sub;[exact rg|lia|lia]).
 assert (ss:rng R (shadow_of(ac_s1 F+104)) 1) by (eapply ExecF.rng_sub;[exact rsh| |];rewrite !ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia).
 assert (aligned:(ac_s1 F+104) mod 8=0) by (Z.div_mod_to_equations;lia).
 eapply (A_take.dsl_take_specA R (ac_s1 F) (V_A F) (ac_s1 F+104) c (to_bytes(d_prog d)) cap (ac_lo F) old m fr fc);
   first [assumption|right;unfold VSIZE,SAU_V_SIZE in *;lia|unfold amem_rng,SHB,HIGHMEM_LO,VSIZE,SAU_V_SIZE in *;lia].
Qed.
End Take.
