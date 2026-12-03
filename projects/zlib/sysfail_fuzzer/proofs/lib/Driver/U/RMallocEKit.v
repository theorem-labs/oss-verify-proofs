(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require MM_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

 
Definition rbu (st : mstate) : Prop := c_brk (ctx st) = BrkUntried.
Definition rback (st0 st : mstate) : Prop := rbu st -> rbu st0.
Definition eform (e : word) : Prop := 1 <= bv_unsigned e <= 4095.
Definition eok (st0 : mstate) (e0 e : word) : Prop := e = e0 \/ (rbu st0 /\ eform e).

 
Lemma eok_refl st0 e : eok st0 e e.
Proof. left. reflexivity. Qed.

Lemma eok_trans st0 a b c : eok st0 a b -> eok st0 b c -> eok st0 a c.
Proof. unfold eok. intros [->|[U F]] [->|[U' F']]; tauto. Qed.

Lemma eok_lift st0 st e0 e : rback st0 st -> eok st e0 e -> eok st0 e0 e.
Proof. unfold eok, rback. intros RB [->|[U F]]; [left; reflexivity| right; split; [apply RB; exact U| exact F]]. Qed.

Lemma eok_form st0 e0 e : rbu st0 -> eform e -> eok st0 e0 e.
Proof. intros U F. right. split; assumption. Qed.

Lemma rback_refl st : rback st st.
Proof. intros U. exact U. Qed.

Lemma rback_trans st0 st1 st2 : rback st0 st1 -> rback st1 st2 -> rback st0 st2.
Proof. unfold rback. auto. Qed.

Lemma rback_of_eq st0 st : c_brk (ctx st) = c_brk (ctx st0) -> rback st0 st.
Proof. unfold rback, rbu. intros E U. rewrite <- E. exact U. Qed.

Lemma rback_of_tried st0 st : c_brk (ctx st) <> BrkUntried -> rback st0 st.
Proof. unfold rback, rbu. intros N U. contradiction. Qed.

Lemma rback_eq_l st0 st0' st : c_brk (ctx st0') = c_brk (ctx st0) -> rback st0' st -> rback st0 st.
Proof. unfold rback, rbu. intros E RB U. rewrite <- E. exact (RB U). Qed.

 
Lemma eform_errno_of r e : errno_of r = Some e -> eform (Z_to_bv 64 e).
Proof.
  intros H. destruct (errno_of_Some r e H) as [_ HE]. unfold eform. rewrite unsigned_lit by lia. lia.
Qed.

Lemma eform_lit e : 1 <= e <= 4095 -> eform (Z_to_bv 64 e).
Proof. intros H. unfold eform. rewrite unsigned_lit by lia. exact H. Qed.

 
Lemma eform_mmap_fix e : 1 <= e <= 4095 -> eform (Z_to_bv 64 (MM_syscalls.mmap_fix_errno e)).
Proof. intros H. apply eform_lit. unfold MM_syscalls.mmap_fix_errno. destruct (Z.eqb_spec e 1); lia. Qed.

 
Lemma eok_sysret st0 e0 e1 r : eok st0 e0 e1 -> (forall e, errno_of r = Some e -> rbu st0) -> eok st0 e0 (sysret_errno r e1).
Proof.
  intros OK U. unfold sysret_errno. destruct (errno_of r) as [e|] eqn:E; [| exact OK].
  right. split; [exact (U e eq_refl)| exact (eform_errno_of r e E)].
Qed.



Definition ras_errE (st0 st1 : mstate) (idx : Z) (errv errv' : word) : Prop :=
  (idx = -1 -> eform errv') /\ (idx <> -1 -> eok st0 errv errv') /\ rback st0 st1.

Lemma ras_errE_succ st0 st1 idx errv errv' : idx <> -1 -> eok st0 errv errv' -> rback st0 st1 -> ras_errE st0 st1 idx errv errv'.
Proof. intros N E B. split; [intros X; contradiction| split; [intros _; exact E| exact B]]. Qed.

Lemma ras_errE_fail st0 st1 errv errv' : eform errv' -> rback st0 st1 -> ras_errE st0 st1 (-1) errv errv'.
Proof. intros Fm B. split; [intros _; exact Fm| split; [intros X; exfalso; apply X; reflexivity| exact B]]. Qed.

 
Definition ram_postE (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : mstate) (s : PState) (lo : Z) (m : mem) (errv : word)
    (st1 : mstate) (mo : optr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (pw st1 mo) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ rw_cells psegsUS m' (errno_addr tp) [C4 errv']
    /\ rauxv_ok m' (bv_unsigned sp)
    /\ rpres_except (fun a => ralloc_fp (fun k => k <> RKGroup) st1 lo (bv_unsigned sp) a \/ fresh_addr st a) m m'
    /\ rmrep st1 m' /\ ticks_ok st1
    /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ am_rel st st1 mo
    /\ match mo with Some _ => eok st errv errv' | None => eform errv' end
    /\ rback st st1.

Definition ralloc_meta_stmtE (am_pre : mstate -> Prop) : Prop :=
  forall (R : Type) (k : mstate -> optr -> Malloc.M R) (bail : Malloc.M R) (o : mem)
         (s : PState) (Q : R -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : mstate) (lo : Z) (errv : word),
  am_pre st -> rmrep st m -> ticks_ok st -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RAM_STACK ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] -> mem_inv psegsUS m ->
  tp = Z_to_bv 64 (addr! (AddrUS.d_builtin_tls + 0xc8)) ->
  (forall st1 mo s' ms',
     ram_postE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m errv st1 mo s' ms' ->
     brk_link_ps st1 s' ->
     rimplT o (k st1 mo) s' Q ms') ->
  rimplT o (alloc_meta st k bail) s Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ralloc_meta_entry) fc None m (seg_rom psegsUS)).

 
Lemma ram_post_of_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m errv st1 mo s' ms' :
  ram_postE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m errv st1 mo s' ms' ->
  ram_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st s lo m st1 mo s' ms'.
Proof.
  intros (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & E & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', errv'. repeat (split; [assumption|]). exact H11.
Qed.

End CANSEC1.
