(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Cells.
Context {rc:runConstT}.
Lemma handle (m:mem) a hw :
 rw_cells psegsAUS m a [C8(wz hw)] ->
 ov_read_bytes psegsAUS m (wa a) 1=Some [Z_to_bv 8 (hw mod 256)].
Proof.
 intro cell. pose proof (rw_cells_bytes_at _ _ _ _ cell) as bytes.
 pose proof (bytes_at_ov_read psegsAUS m a (cells_bytes [C8(wz hw)]) 0 1 bytes ltac:(change (1<=8)%nat;lia)) as read.
 rewrite Z.add_0_r in read. rewrite read. do 2 f_equal.
 cbn [cells_bytes cbytes le8 word_to_le_bytes Z_to_le_bytes firstn skipn app].
 f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap,bv_modulus.
 change ((hw mod 18446744073709551616) mod 256=(hw mod 256) mod 256).
 rewrite Z.mod_mod by lia. pose proof (Z.div_mod hw 18446744073709551616 ltac:(lia)) as eq.
 symmetry. apply Z.mod_unique with (q:= -72057594037927936*(hw/18446744073709551616)+(hw/256)).
 - left;apply Z.mod_pos_bound;lia.
 - pose proof (Z.div_mod hw 256 ltac:(lia));lia.
Qed.
Lemma spill F FB R (d:DS) s m c : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
 fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
 (exists old,rw_cells psegsAUS m (ac_s1 F-16) [C8 old]) /\ rng R (ac_s1 F-16) 8 /\
 (forall off n,0<=off -> 0<=n -> off+n<=120 -> rng R (ac_s1 F+off) n).
Proof.
 intros ok top (stack & _) inv. destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (la & lb & er & opened).
 pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stk & _).
 pose proof ok as (_ & floor & depth & ceiling & bound & _ & _ & reach & _). unfold ARM_STACK_A,SAU_DS_FRAME in *.
 change (Frame.stk psegsAUS m (ac_lo F) (ac_sp F)) in stk.
 destruct (FreeFrameBand.stack_bytes psegsAUS m _ _ (ac_s1 F-16) 8 stk ltac:(lia) ltac:(lia)) as (bytes & spot).
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.c8_of_CB _ _ _ spot) as (old & framed & _).
 split;[now exists old|]. split;[|intros off n lo nn endp];eapply ExecF.rng_sub;[exact stack|lia|lia|exact stack|lia|lia].
Qed.
End Cells.
