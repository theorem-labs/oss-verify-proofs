(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA StreamInitStaticA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
Import ListNotations. Local Open Scope Z_scope.
Section Pre.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
 (LA LBL:list (aptrA*Z*Z)) (er ra:word) (fc:bv 32) (depth:Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Lemma prepare : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> fpA F R -> AMalloc_iface.aresv_ok (ac_L F) resv ->
 MemInvAo LR HP AI G R d s m c LA LBL er -> dinv d -> d_alloc_n d + 1 < 2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
 0<depth<=32768 ->
 A_irwStmt.zi_hook_preA AI resv (ac_L F) R d s (ac_lb G++LA) LBL (ac_fk G) m ra (wz sp) (wz RATP_A) fc (ac_lo F) depth.
Proof.
 intros ctx top fp reserved inv di ticks ra_ok fc_ok limit.
 pose proof inv as (_ & _ & wf & _ & _ & heap & (HA & _ & _ & blocks & _) & ef & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & shstack & _).
 pose proof (actx_okA_site F ctx) as (align & lo & room & height & high & _ & _ & run_top & _).
 pose proof fp as (stkr & stks & image & images & _).
 pose proof (vw_sched32 _ wf) as sched. pose proof (vw_alloc_n _ wf) as alloc. pose proof (@ATOP_lo rc) as al.
 unfold ARM_STACK_A,SAU_DS_FRAME in top,room. unfold A_irwStmt.zi_hook_preA. rewrite unsigned_lit by lia.
 repeat match goal with |- _ /\ _ => split end;
 first [exact reserved|exact StreamInitStaticA.hook_clients|exact blocks|exact ef|exact (di_ids _ di)|exact mi|exact rt|exact (vw_cfg _ wf)|exact ra_ok|exact fc_ok|exact stkr|exact stks|exact image|exact images|solve [rewrite <-app_assoc;exact heap]|reflexivity|solve [unfold HIGHMEM_LO;lia]|idtac].
 - exact (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
 - unfold sp in *. clear -align top. Z.div_mod_to_equations;lia.
 - unfold stk_shz0. eapply (ShadowKitA.shz0_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A); [| | | | |exact shstack];unfold ARM_STACK_A;lia.
Qed.
End Pre.
