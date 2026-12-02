(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB KitB WalkB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB GzWriteCallsB GzDeflCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** gzclose_w's four free sites (the returns after its calls of free) are allocation sites. *)
Lemma gw_site_o : In 0x9b600 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_i : In 0x9b61c ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_p : In 0x9b648 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_site_s : In 0x9b678 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gw_sp32 : forall (sp : word), 32 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32.
Proof.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** gzclose_w's result from close's result: Z_ERRNO if it failed, else [rv] (GzC2W/PGzCloseW's [cw_val]). *)
Definition gw_val (rv : Z) (rr : Z + Z) : Z := match rr with inr _ => Z_ERRNO | inl _ => rv end.

(** close's C result, and as a0 holds it. *)
Definition gw_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

(** close's result relation ([GzWriteCallsB.close_wr_cspecA]'s). *)
Definition gw_closeR {St : Type} (rr : Z + Z) (_ : St) (m' : mem) (a0' : word) : Prop :=
  match rr with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end /\ errno_cellA m'.

Lemma gw_lor_ones : forall y, 0 <= y < 2 ^ 64 -> Z.lor 18446744073709551615 y = 18446744073709551615.
Proof.
  intros y Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.lor_comm.
  destruct (Z.eq_dec y 0) as [E|E]; [subst y; reflexivity|].
  apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.

(** [((ret != -1) - 1) | s2] as the code computes it (sltiu, addw, or): s2 if close returned 0, else -1
    (GzC2W/PGzCloseW's [cw_or_val], in the form the ASan stepper leaves). *)
Lemma gw_or_val : forall rv rr,
  wz (Z.lor (bv_swrap 32 (Z.b2z (gw_rc rr mod 18446744073709551616 <? 18446744073709551615) + -1)
               mod 18446744073709551616)
            (bv_unsigned (gzw rv))) = gzw (gw_val rv rr).
Proof.
  intros rv [v|v]; cbn [gw_rc gw_val].
  - change (bv_swrap 32 (Z.b2z (0 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 0.
    rewrite Z.lor_0_l. apply Z_to_bv_bv_unsigned.
  - change (bv_swrap 32 (Z.b2z (-1 mod 18446744073709551616 <? 18446744073709551615) + -1)
              mod 18446744073709551616) with 18446744073709551615.
    pose proof (bv_unsigned_in_range 64 (gzw rv)) as R. unfold bv_modulus in R. cbn in R.
    rewrite gw_lor_ones by lia. unfold gzw, Z_ERRNO. change ((-1) mod 2 ^ 64) with 18446744073709551615. reflexivity.
Qed.

Section GzCloseW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.
Hypothesis Hpc : pc_of FGzclose_w = 0x9b4ac.
Hypothesis Hpc_z : pc_of FGz_zero = 0x99320.
Hypothesis Hpc_c : pc_of FGz_comp = 0x9a984.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcpc_c : cpc_of CClose = 0xc7168.
Hypothesis Hcpc_d : cpc_of CDeflateEnd = 0x9bff0.
Hypothesis Hstk_z : 32 + stack_of FGz_zero <= stack_of FGzclose_w.
Hypothesis Hstk_c : 32 + stack_of FGz_comp <= stack_of FGzclose_w.
Hypothesis Hstk_e : 32 + stack_of FGz_error <= stack_of FGzclose_w.
Hypothesis Hstk_d : 32 + cstack_of CDeflateEnd <= stack_of FGzclose_w.
Hypothesis Hstk_f : 32 + cstack_of CFree <= stack_of FGzclose_w.
Hypothesis Hstk_cl : 32 + cstack_of CClose <= stack_of FGzclose_w.
Hypothesis Hstk_rt : 32 + RT_STACK <= stack_of FGzclose_w.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
(** What the gz layer owns is 8-aligned (malloc chunks; PGzclose_rB and PGzlookOkB take the same law). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** The callees' budgets within gzclose_w's: each fake-frame depth at most gzclose_w's, the live chunks of gz_zero,
    gz_comp and gz_error added up, gz_error's credit and gz_init's part nonnegative. *)
Hypothesis Hfk_z : (fk_of FGz_zero <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_c : (fk_of FGz_comp <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzclose_w)%nat.
Hypothesis Hfk_d : (cfk_of CDeflateEnd <= fk_of FGzclose_w)%nat.
Hypothesis Hlv : (lv_of FGz_zero + lv_of FGz_comp + lv_of FGz_error <= lv_of FGzclose_w)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The write side's credit (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hzero : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis Hcomp : gz_comp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HDEND : dend_cspecA gops addr zrd dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of cfk_of.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis HCLOSE : close_wr_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of wr_ok.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9; PGzclose_rB takes the same two). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation FRC4 s2 s1 s0 ra := [C8 s2; C8 s1; C8 s0; C8 ra].

Local Ltac laws :=
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of client cfk_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA bsegs node nstep obsF c0 s (fun a s' cf' => implMA bsegs node nstep obsF (k a) s' Q cf') cf ->
  implMA bsegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind bsegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA bsegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** ** Inside gzclose_w's frame *)

(** gzclose_w's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world (at
    the entry: [c], [s], [m], [Σ0]) framed below gzclose_w's frame, the runtime's invariant, and the live set's
    bookkeeping since the entry ([O0]). *)
Definition gwI (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 O : list (ptr * Z)) (Σ : rts RT)
    (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s st m m1 sp ERRNO_IV
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -32)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O
  /\ errno_cellA m1.

(** At the frame push (the free stack lies above the image, so above errno's cell). *)
Lemma gwI_init : forall sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo ->
  munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp -> errno_cellA m -> 0x627000 <= lo ->
  gwI sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] MU WM Hmi HART Hst Hlo Hec Hseg.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite gw_sp32 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply live_keep_refl|].
  apply (errno_munch m m1 _ Hec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I].
Qed.

(** After a callee's return at gzclose_w's frame; the callee's client writes [Xc] lie within errno's cell. *)
Lemma gwI_call : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc
         (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & _)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' HXc HART' Hmi' Hst' Efr' Esp' Hlk' Hlo Hec'.
  laws.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ Xc ERRNO_IV Hf' ltac:(rewrite gw_sp32 by lia; lia)
                                               HXc))|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk')| exact Hec'].
Qed.

(** What the gz layer owns, up to a permutation. *)
Lemma gwI_perm : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> Permutation O O' -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ st m1 (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & Hec)
         HP.
  laws.
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|].
  split; [exact Hf|]. split; [exact Hmi1|]. split; [exact HART|]. split; [exact Hst|].
  split.
  { rewrite Forall_forall in Hl |- *. intros x Hx. apply Hl.
    eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx]. }
  split; [exact Hcl|]. split; [exact Hcf|].
  split; [rewrite <- (Permutation_length HP); exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|].
  split; [exact (live_keep_perm_r _ _ _ _ _ _ HP Hlk)| exact Hec].
Qed.

Lemma gwI_eqO : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  O = O' -> gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> gwI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using. intros. subst. assumption. Qed.

Lemma gwI_envA : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> tp = wz TP_A -> env_A Σ c st m1 O (wz (bv_unsigned sp + -32)) tp lo.
Proof using.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & _ & Hl & Hcl & Hcf & Hbd & _) Htp.
  exact (conj He (conj Htp (conj Hl (conj Hcl (conj Hcf Hbd))))).
Qed.

(** A callee's [call_ok] at gzclose_w's frame. *)
Lemma gwI_call_ok : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> lo + 32 + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  call_ok RT Σ m1 (wz (bv_unsigned sp + -32)) lo.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & Hst & _ & _ & _ & _ & _ & Esp & _) H0 H1 H2 H3.
  laws. pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  unfold RT_STACK in H1. unfold call_ok.
  rewrite gw_sp32 by lia.
  split; [exact Hst|]. split; [rewrite Esp; exact H0|]. split; [unfold RT_STACK; lia|]. split; [lia|].
  replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact H3.
Qed.

(** The state block: addressable, below the stack, a live chunk. *)
Lemma gwI_self : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1 (p : ptr),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 -> In (p, GZ_STATE_SIZE) O ->
  acc bsegs m1 (addr p) 248 /\ 0 < addr p /\ addr p + 248 <= rt_sp0 RT Σ - STACK_WIN
  /\ In (addr p, GZ_STATE_SIZE) (rt_live RT Σ).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 p (_ & _ & _ & HART & _ & Hl & _) Hin.
  rewrite Forall_forall in Hl. pose proof (Hl _ Hin) as HinL. cbn [fst snd] in HinL.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART HinL) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART HinL) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe. split; [exact Hacc|]. split; [exact Hp0|]. split; [lia| exact HinL].
Qed.

(** gzclose_w's world, its frame across a callee, from the callee's post. *)
Lemma gw_ret : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (rao s0o s1o s2o : word)
    (Xc : list (Z * Z)),
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gwI sp tp lo c s m Σ0 O0 O' Σ' st' m2 /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR He Hf HXc HXf HART Hmi Hst Efr Esp Hlk
         Hlo Hec2.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  split; [exact (gwI_call sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc HI He Hf HXc HART Hmi Hst Efr Esp Hlk Hlo Hec2)|].
  apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
    [exact Hf| rewrite Es; lia| apply HXf; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia].
Qed.

(** At a callee's entry [pcc] from gzclose_w's frame (return address [rac]): the state block in s0, s1 [s1v], s2
    [s2v], the arguments [Pa] of a0..a2; what the gz layer owns [O]; the budget so far [Bud]; the head [hd] and
    what else the rest needs of memory [Pm]. *)
Definition gw_atX (rac pcc : Z) (Pa : word -> word -> word -> Prop) (s1v s2v : word) (A : Z)
    (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ Pa a0 a1 a2 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At [pc] inside gzclose_w (not a callee's entry): the same, with a0 as [Pa0] says. *)
Definition gw_atP (pc : Z) (Pa0 : word -> Prop) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1 (seg_rom bsegs)
    /\ Pa0 a0 /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At a callee's return [rac] to gzclose_w's frame (memory [m1] at the call): the world carried across, the kept
    regions [K] unchanged since [m1], and the callee's result [P] of the memory and a0. *)
Definition gw_atR (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rac) fc None m2 (seg_rom bsegs)
    /\ frm0 fc /\ gwI sp tp lo c s m Σ0 O0 O Σ st m2
    /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ keeps bsegs K m1 m2 /\ P m2 a0.

(** A callee's post at gzclose_w's frame, as [gw_atR]. *)
Lemma gw_after : forall {T : Type} (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (O' : T -> list (ptr * Z))
    (Xc K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (R : T -> St -> mem -> word -> Prop) (r : T) ms,
  ret_pc (wz rac) = wz rac -> lo + 32 <= bv_unsigned sp ->
  gwI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r) ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  (forall m2 a0, frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> R r st' m2 a0 -> errno_cellA m2) ->
  gz_post bsegs (env_A Σ') frame (wz rac) (wz (bv_unsigned sp + -32)) gp tp (wz A) s1v s2v s3 s4 s5 s6 s7 s8 s9 s10 s11
    c st m1 lo Xc K O' R r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -32))) lo m1 (ms_mem ms) ->
  gw_atR rac s1v s2v A O0 (O' r) K sp gp tp lo c s m m1 Σ0 Σ' st' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 (R r st')
    ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros T rac s1v s2v A O0 O O' Xc K sp gp tp lo c s st st' m m1 Σ0 Σ Σ' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 R
         r ms Erac Hlo HI FR Efr Esp Hlk HXc HXf HE Hpost Haft.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -32)) in Hstk2.
  destruct (gw_ret sp tp lo c s m Σ0 O0 O (O' r) Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR Henv2 Hfr2 HXc HXf HART2 Hmi2
              Hstk2 Efr Esp Hlk Hlo (HE m2 b0 Hfr2 HR)) as (HI2 & FR2).
  unfold gw_atR. exists m2, u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2.
  rewrite Erac. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact FR2|]. split; [exact Hkp2| exact HR].
Qed.

(** A callee's return as a point inside gzclose_w, the head kept. *)
Lemma gw_RtoP : forall (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  In (A, kb) K -> A + Z.of_nat (cells_size hd) <= kb -> rw_cells bsegs m1 A hd ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  gw_atP rac (fun _ => True) s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    hd Pm ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros rac s1v s2v A O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P Bud hd Pm
         ms HK Hkb Hhd HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & _).
  unfold gw_atP. exists m2, (wz rac), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [reflexivity|]. split; [exact I|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact HB|].
  split; [exact FR|]. split; [|exact (HPm m2 Hk)].
  apply (rw_cells_agree bsegs m1 m2 _ _ Hhd). eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia].
Qed.

(** A point inside gzclose_w, what the gz layer owns restated, the budget and the memory facts weakened. *)
Lemma gw_atP_conv : forall pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (Bud Bud' : Prop) hd (Pm Pm' : mem -> Prop) ms,
  O = O' -> (Bud -> Bud') -> (forall m1, Pm m1 -> Pm' m1) ->
  gw_atP pc Pa0 s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  gw_atP pc Pa0 s1v s2v A O0 O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud' hd Pm' ms.
Proof using.
  intros pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Bud' hd Pm
         Pm' ms EO HB HP
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & H1 & H2 & H3 &
          H4 & H5 & H6 & H7).
  subst O'. exists m1, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (HB H4)|].
  split; [exact H5|]. split; [exact H6| exact (HP m1 H7)].
Qed.

(** The path (a NUL-terminated string in a kept region) at a later memory. *)
Lemma gw_path_keeps : forall (m1 m2 : mem) (K : list (Z * Z)) (P : Z) (path : list Z),
  GzContracts.cstr bsegs m1 P path -> In (P, P + (zlen path + 1)) K -> keeps bsegs K m1 m2 ->
  GzContracts.cstr bsegs m2 P path.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 m2 K P path [Hb Hf] Hin Hk. split; [|exact Hf].
  apply (bytes_at_agree bsegs m1 m2 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| exact Hin| lia|].
  unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** The head as gz_error leaves it for gzclose_w: x.have [h], the error [e], no message. *)
Definition gw_hde (g : G) (h e nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : list cell :=
  gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
    (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1.

Lemma gw_hde_size : forall g h e nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. intros. unfold gw_hde. apply gz_head_size. Qed.

Lemma gw_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof using.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma gw_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof using. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

(** ** gzclose_w's post *)

(** The statement's result relation at [file]. *)
Definition gw_R (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m'.

Definition gw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV []
               (fun r => owned (fst r)) (gw_R file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** gzclose_w's post, as [call_contract_Ar] states it, for the entry handle [f] at cost [CT] since the entry's
    [Σ0] (the refund of a result with no handle is 0). *)
Definition gw_Q (f : option G) (file CT : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) : option G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (gw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - CT + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned f) (owned (fst r)).

(** The epilogue at 0x8b15c: ra, s0..s2 back, the frame popped, the return. *)
Lemma gw_exit : forall (file : Z) (r : option G * Z) (O0 : list (ptr * Z)) (Σ0 Σ : rts RT)
    (rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  gwI sp tp lo c s m Σ0 O0 (owned (fst r)) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  gw_R file r st m1 a0 -> frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt bsegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r st)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x9b67c) fc None m1 (seg_rom bsegs)).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file r O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0
         a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 F fc Henv0 Htp
         (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _) FR HR Hfc Hlo.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 32) with 32 in Hsfr. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 6 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge bsegs m1 lo (bv_unsigned sp + -32) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL: Z_STREAM_ERROR, nothing touched. *)
Lemma gwA_wexit : forall (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A Σ c s m (owned None) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks None file s m a0 ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x9b4ac m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Hlaws client cfk_of.
  intros file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv [Hf Ha0] Hec Hlo Hfc HART Hcall.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  subst a0. unfold entry_st.
  destruct Hf as [Hfile _]. cbn in Hfile. subst file.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  zstep. if_lit.
  apply (gw_exit 0 (None, Z_STREAM_ERROR) (owned None) Σ Σ ra s0 s1 s2 sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11
           c s s m m1 lo); [exact Henv0| exact Htp| exact HI| exact FR| | exact Hfc| lia].
  unfold gw_R. cbn [fst snd].
  split; [split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity]| exact I]|].
  split; [unfold Z_STREAM_ERROR; lia| split; [reflexivity| exact Hec1]].
Qed.

(** ** The tail: gz_error, free(path), close(fd), free(state) *)

(** gzclose_w once the buffers are gone, the result so far [rv]: gz_error(state, Z_OK, NULL), free(path), close(fd),
    free(state). *)
Definition gw_tail (g : G) (rv : Z) : M St (option G * Z) :=
  gbind gops (gz_error gops g Z_OK None) (fun g1 =>
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, gw_val rv rr))))).

(** From gz_error's return (0x8b10c): path's check passes; a0 := path; jal free. *)
Lemma gwA_aE : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  (forall m2 a0, P m2 a0 ->
     rw_cells bsegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b62c (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b648 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HP HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  pose proof (HP m2 a0 Hr) as Hhead2. pose proof (HPm m2 Hk) as Hpm2. clear Hr.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 32). hb (addr (g_self g) + 32).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(path)'s return (0x8b128): fd's check passes; a0 := fd; jal close. *)
Lemma gwA_aP : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb -> - 2 ^ 31 <= g_fd g < 2 ^ 31 ->
  rw_cells bsegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b648 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b664 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp
               tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g h e O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hfd Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x9b648 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud _ Pm ms HK ltac:(rewrite gw_hde_size; change (Z.of_nat 136) with 136; lia) Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 28). hb (addr (g_self g) + 28).
  pose proof Hhead2 as Hh. unfold gw_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From close's return (0x8b144): s1 := ((ret != -1) - 1) | s2, the result (sltiu, addw, or); a0 := the state
    block; jal free. *)
Lemma gwA_aC : forall (g : G) (h e rv : Z) (rr : Z + Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b664 (wz 2147450880) (gzw rv) (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 (gw_closeR rr st) ms ->
  evt bsegs (gw_atX 0x9b678 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g h e rv rr O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp
         outp start skip how eof past rst pad0 pad1 Pm ms HK Hkb Hhead HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  assert (Hhead2 : rw_cells bsegs m2 (addr (g_self g)) (gw_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ Hhead). rewrite gw_hde_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia]. }
  pose proof (HPm m2 Hk) as Hpm2.
  destruct Hr as [Hr _].
  assert (Ea0 : a0 = wz (gw_rc rr)).
  { destruct rr as [v|v]; cbn [gw_rc]; [destruct Hr as [_ E]; exact E| rewrite Hr, gzw_wz; reflexivity]. }
  subst a0. clear Hr.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep.
  unfold keep in Kh, KI.
  rewrite gw_or_val.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(state)'s return (0x8b158): a0 := s1, then the epilogue. *)
Lemma gwA_aS : forall (file rv : Z) (rr : Z + Z) (O0 : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (A : Z)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) ms,
  env c s m O0 sp tp lo -> tp = wz TP_A -> lo + 32 <= bv_unsigned sp -> in_int rv ->
  gw_atR 0x9b678 (gzw (gw_val rv rr)) (gzw rv) A O0 [] K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3
    s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of Hlaws client cfk_of.
  intros file rv rr O0 K sp gp tp A lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms Henv0 Htp
         Hlo Hrv (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI &
                  FR & _ & _).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec2).
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ FR) as KFR. clear FR.
  zstep.
  unfold keep in KI, KFR.
  apply (gw_exit file (None, gw_val rv rr) O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m2 lo);
    [exact Henv0| exact Htp| exact KI| exact KFR| | exact Hfc| exact Hlo].
  unfold gw_R. cbn [fst snd].
  split; [split; [reflexivity| exact I]|].
  split; [destruct rr; cbn [gw_val]; unfold Z_ERRNO, in_int in *; lia| split; [reflexivity| exact Hec2]].
Qed.

(** From gz_error's entry (the buffers gone, what the gz layer owns the state block, the message and the path) to
    gzclose_w's post: gz_error(state, Z_OK, NULL), free(path), close(fd), free(state), the result.  The budget so far
    leaves gz_error's credit and live chunks. *)
Lemma gw_tailA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0) (wz 2147450880)
       (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gw_tail g rv) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> &
                   (-> & -> & ->) & Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & Hfrm1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & HecI).
  (* errno's cell lies in the image, below the frame (close's footprint) *)
  pose proof (af_sp0_range RT AF Σ m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  (* gz_error(state, Z_OK, NULL) *)
  unfold gw_tail. rewrite (gbind_mbind _ _ (gz_error gops g Z_OK None)).
  pose proof (HERR g Z_OK None 0 [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt inp outp start skip how eof past rst
                pad0 pad1 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 ltac:(unfold GZ_STATE_SIZE; lia)
                Hplen (or_introl eq_refl) ltac:(cbn; lia) HOr Hmok Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact HE. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [exact Hhead|]. split; [exact Hpcs|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfr1 & Hcr1 & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  (* gz_error's result: no message, the rest of the handle g's *)
  destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (ms1 & [Hp1 _] & _).
  destruct Hp1 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                   _ & _ & _ & _ & _ & HR1).
  destruct HR1 as ((h' & e' & msg' & Eg' & _ & _) & _ & Hnone & _).
  subst g'. pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'. clear Hnone.
  cbv beta.
  change (implMA bsegs node nstep obsF
            (gbind gops (gfree gops (Some (fst (g_path g)))) (fun _ =>
             gbind gops (c_close gops (g_fd g)) (fun rr =>
             gbind gops (gfree gops (Some (g_self g))) (fun _ =>
             gret gops (None, gw_val rv rr))))) st1
            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf1).
  rewrite (gbind_mbind _ _ (gfree gops (Some (fst (g_path g))))).
  (* to free(path)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (gw_atX 0x9b648 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f)
              [(g_self g, GZ_STATE_SIZE); (fst (g_path g), zlen (snd (g_path g)) + 1)]
              sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ1
               /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms [Hpost Haft].
    eapply (gwA_aE g h' e').
    7: exact (gw_after 0x9b62c _ _ _ _ _ _ [] _ sp gp tp lo c s st st1 m m1 Σ0 Σ Σ1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ _ ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr1 Hsp01 Hlk1 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf HecI) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - intros m2 a0' (_ & _ & _ & Hh2 & _). exact Hh2.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms2 c2 Hat2 HA2.
  destruct Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & ->
                    & Hfc2 & HI2 & [Bcr2 Blen2] & FR2 & Hhead2 & _).
  pose proof HI2 as (_ & Hfrm2 & _ & HART2 & _ & _ & _ & _ & _ & Efr2 & Esp2 & _ & Hec2).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI2 ltac:(left; reflexivity)) as (_ & _ & HAst2 & _).
  (* free(path) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) (zlen (snd (g_path g)) + 1)) as HF.
  rewrite Hcpc_f in HF.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA2.
  { exact HF. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_p|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI2 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc2. }
  { exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true). }
  { exact HART2. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI2 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 (eq_trans Hvs1 Hvs)) as Ec. lia. }
  { rewrite Efr2. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HA3 & Hfr2' & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta. rewrite (gbind_mbind _ _ (c_close gops (g_fd g))).
  (* to close's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b664 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HA3)).
  { intros ms [Hpost Haft].
    eapply (gwA_aP g h' e' _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    10: exact (gw_after 0x9b648 _ _ _ _ _ _ [] _ sp gp tp lo c s st1 st2 m m2 Σ0 Σ1 Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI2 FR2 Hfr2' Hsp02
                 Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec2) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - lia.
    - exact Hhead2.
    - intros m3 _. exact I.
    - split; lia. }
  intros ms3 c3 Hat3 HA4.
  destruct Hat3 as (m3 & v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & _).
  pose proof HI3 as (_ & Hfrm3 & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  (* close(fd) *)
  pose proof (HCLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(unfold in_int; lia)) as HCl. rewrite Hcpc_c in HCl.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA4.
  { exact HCl. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfrm3 Hwr0)| split; [reflexivity| exact Hec3]]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros rr st3 cf3 (Σ3 & HA5 & Hfr3' & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  cbv beta. rewrite (gbind_mbind _ _ (gfree gops (Some (g_self g)))).
  (* to free(state)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
           (gw_atX 0x9b678 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gzw (gw_val rv rr)) (gzw rv)
              (addr (g_self g)) (owned f) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ3 st3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT <= rt_credit RT Σ3
               /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (gw_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf3 mat_stable_true (asta_pin RT Σ3 _ _ cf3 HA5)).
  { intros ms [Hpost Haft].
    eapply (gwA_aC g h' e' rv rr _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    6: exact (gw_after 0x9b664 _ _ _ _ _ _ ERRNO_IV _ sp gp tp lo c s st2 st3 m m3 Σ0 Σ2 Σ3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 gw_closeR rr ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr3' Hsp03 Hlk3
                (fun _ H => H) HXf3 (fun _ _ _ HR => proj2 HR) Hpost Haft).
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m4 _. exact I.
    - split; lia. }
  intros ms4 c4 Hat4 HA6.
  destruct Hat4 as (m4 & w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & -> & ->
                    & Hfc4 & HI4 & [Bcr4 Blen4] & FR4 & _ & _).
  pose proof HI4 as (_ & _ & _ & HART4 & _ & _ & _ & _ & _ & Efr4 & Esp4 & Hlk4 & Hec4).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI4 ltac:(left; reflexivity)) as (_ & _ & HAst4 & _).
  (* free(state) *)
  pose proof (Hfree [] [] (g_self g) GZ_STATE_SIZE) as HFs. rewrite Hcpc_f in HFs.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA6.
  { exact HFs. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_s|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI4 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc4. }
  { exact (pin_fdfs_only _ (cfg_model cf3) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf3) mat_stable_true). }
  { exact HART4. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI4 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs)))) as Ec. lia. }
  { rewrite Efr4. lia. }
  { lia. }
  { lia. }
  intros u' st4 cf4 (Σ4 & HA7 & Hfr4' & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4').
  cbv beta. rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_post Σ4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, gw_val rv rr) st4) cf4
           mat_stable_true (asta_pin RT Σ4 _ _ cf4 HA7)).
  - intros ms [Hpost Haft].
    exact (gwA_aS file rv rr (owned f) _ sp gp tp (addr (g_self g)) lo c s m m4 Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 _ ms Henv0 Htp Hlo32 Hrv
             (gw_after 0x9b678 _ _ _ _ _ _ [] _ sp gp tp lo c s st3 st4 m m4 Σ0 Σ3 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u' ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI4 FR4 Hfr4' Hsp04
                Hlk4' (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec4) Hpost Haft)).
  - intros c' H. destruct (asta_unpin RT Σ4 (fun _ => True) _ _ c' H) as [HA' _].
    exists Σ4. split; [exact HA'|].
    split; [rewrite Hfr4'; exact Efr4|]. split; [cbn [fst cr_backo]; lia|]. split; [rewrite Hsp04; exact Esp4|].
    split; [exact (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))))|]. split; [lia|].
    exact (live_keep_trans _ _ _ _ _ _ _ Hlk4 Hlk4').
Qed.

(** ** The buffers: deflateEnd and free(out) unless direct, free(in) *)

(** A runtime callee by its [call_contract_Au], with nothing after it in the model action (PGzclose_rB's). *)
Lemma implMA_callAu0 : forall {A : Type} (act : @M St A) s (Q : A -> St -> config -> Prop) pc stk fk cr lv O X K O'
    pre Bs R (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
                       R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) -> Q r s' cf') ->
  implMA bsegs node nstep obsF act s Q cf.
Proof using.
  intros A act s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
         s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC0 Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
         Hlv0 HA Hk.
  eapply implMA_mono; [exact (HC0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m c s lo Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
                               Hfk Hcr Hlv0 HA)|].
  exact Hk.
Qed.

(** What gzclose_w does once gz_comp has run (the plain model, cut at its callees): with buffers,
    deflateEnd and free(out) unless direct, then free(in). *)
Definition gw_bufs (g : G) : M St unit :=
  if negb (g_size g =? 0) then
    gbind gops (if g_direct g =? 0 then
                  gbind gops (match s_z (g_strm g) with
                              | ZDef d => gbind gops (gd_end gops d) (fun _ => gret gops tt)
                              | _ => gunr gops
                              end) (fun _ => gfree gops (b_ptr (g_out g)))
                else gret gops tt) (fun _ => gfree gops (b_ptr (g_in g)))
  else gret gops tt.

(** At 0x8b098 (size's check passed, a0 = &state->size): a0 := size. *)
Lemma gwA_wS : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 <= g_size g < 2 ^ 31 ->
  gw_atP 0x9b5b8 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
    st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ
               st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. rewrite sx32_wz by lia.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size = 0: beqz to 0x8b0fc. *)
Lemma gwA_wZ : forall (g : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  g_size g = 0 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gw_atP 0x9b61c (fun _ => True) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4
               s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using.
  intros g A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  rewrite Hsz.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. if_lit.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct = 0: a0 := the stream; jal deflateEnd. *)
Lemma gwA_wD : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g = 0 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh. rewrite Hdir in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  do 2 zstep.
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** At 0x8b09c, size <> 0: direct's check passes; a0 := direct; direct <> 0: to 0x8b0e0. *)
Lemma gwA_wI : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 -> g_direct g <> 0 -> - 2 ^ 31 <= g_direct g < 2 ^ 31 ->
  gw_atP 0x9b5bc (eq (wz (g_size g))) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o
    s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atP 0x9b600 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao
               s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself Hsz Hszr Hdir Hdirr
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m1 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m1 (addr (g_self g) + 64). hb (addr (g_self g) + 64).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2.
  2: { exfalso. apply Hdir.
       try (change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia).
       apply (mod64_int_eq_l _ _ K2); lia. }
  unfold keep in KI, Khd.
  apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** From deflateEnd's return (0x8b0c4): out's check passes; a0 := out; jal free. *)
Lemma gwA_aD : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gw_atR 0x9b5e4 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atX 0x9b600 0x58a6c (fun a0 _ _ => a0 = wz outp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gw_RtoP 0x9b5e4 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(unfold head_cells; rewrite gz_head_size; change (Z.of_nat 136) with 136; lia)
                Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 56). hb (addr (g_self g) + 56).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0e0 (free(out)'s return, or a direct handle): in's check passes; a0 := in; jal free. *)
Lemma gwA_pO : forall (g : G) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  gw_atP 0x9b600 (fun _ => True) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
    s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz inp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm ms HA0 HA1 Hself
         (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
          HB & FR & Hhead2 & Hpm2).
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 48). hb (addr (g_self g) + 48).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** At 0x8b0fc (the buffers gone): a0 := the state block, a1 := 0, a2 := 0; gz_error(state, Z_OK, NULL).  What the
    gz layer owns is reordered for gz_error's statement (the message, then the path). *)
Lemma gwA_wE : forall (g : G) (O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) (Pa0 : word -> Prop) ms,
  gw_atP 0x9b61c Pa0 (wz 2147450880) s2v (addr (g_self g)) O0
    ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) sp gp tp lo c s m Σ0 Σ st
    rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
               (wz 2147450880) s2v (addr (g_self g)) O0
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
               sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using Hlaws client.
  intros g O0 sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm Pa0 ms
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof (gwI_perm sp tp lo c s m Σ0 O0 _ ((g_self g, GZ_STATE_SIZE) :: msg_allocs g
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) Σ st m1 HI
                (perm_skip _ (Permutation_cons_append (msg_allocs g) _))) as HI'.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  pose proof (keep_intro _ HI') as KI. clear HI HI'.
  do 4 zstep.
  unfold keep in Khd, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; [reflexivity| split; reflexivity]|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** What deflateEnd's call needs of a compressing handle with buffers (PGzclose_rB's [gc_iend_pre], for the
    deflate state). *)
Lemma gw_dend_pre : forall (g : G) (pi po : ptr) (d : DS),
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  owned (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) ++ dblocks d
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
               :: fp_of addr (dblocks d))
       [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
        (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
  /\ owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       [(addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)]
  /\ Forall (fun iv => addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= addr (g_self g) + GZ_OFF_STRM)
       (fp_of addr (dblocks d))
  /\ Forall (fun iv => 0 < fst iv) (fp_of addr (dblocks d))
  /\ (forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), zlen (snd (g_path g)) + 1)
                                :: msg_allocs g) ++ dblocks d) sp'
                    [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
                     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))])
  /\ (forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (owned (Some g)))).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros g pi po d Ez Ein Eout Hsz Hdisj Hrng.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  assert (Hdb : forall iv, In iv (fp_of addr (dblocks d)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Dpath : Forall (fun jv => addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) <= fst jv
                                    \/ snd jv <= addr (fst (g_path g))) (fp_of addr (dblocks d))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply gw_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  split.
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  split.
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply gw_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply gw_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  split.
  { apply Forall_cons; [| apply Forall_nil]. exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  split.
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hdb _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  split.
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hdb _ Hj). }
    exact (proj1 (R _ Hj')). }
  split.
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)).
      split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|]. cbn [fst snd]. lia. }
  intros iv Hiv. right. exact (Hdb iv Hiv).
Qed.

(** From free(in)'s entry (what the gz layer owns: the state block, in, the path and the message) to gzclose_w's
    post: free(in), then the tail. *)
Lemma gw_freeinA : forall (g : G) (pi : ptr) (n : Z) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       ((g_self g, GZ_STATE_SIZE) :: (pi, n) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gfree gops (Some pi)) st
    (fun _ s' cf' => implMA bsegs node nstep obsF (gw_tail g rv) s'
                       (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf') cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_e Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi n f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp
         start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk
         Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI ltac:(left; reflexivity)) as (_ & _ & HAst1 & _).
  (* free(in) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) pi n)
    as HFi.
  rewrite Hcpc_f in HFi.
  eapply implMA_callAu0.
  17: exact HAe.
  { exact HFi. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_i|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta.
  (* to gz_error's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply gwA_wE.
    eapply (gw_RtoP 0x9b61c _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x9b61c _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02
                Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_tailA g f file rv CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 c s m lo nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp
           Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From deflateEnd's entry (a compressing handle with buffers) to gzclose_w's post: deflateEnd, free(out), then
    free(in) and the tail. *)
Lemma gw_dendA : forall (g : G) (pi po : ptr) (d : DS) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (nxt start skip how eof past rst ni no ti to ao : Z)
    (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> msg_ok g -> in_int rv ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  s_z (g_strm g) = ZDef d -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d)) cf ->
  implMA bsegs node nstep obsF (gbind gops (gd_end gops d) (fun _ => gret gops tt)) st
    (fun _ x1 y1 => implMA bsegs node nstep obsF (gfree gops (Some po)) x1
       (fun _ x2 y2 => implMA bsegs node nstep obsF (gfree gops (Some pi)) x2
          (fun _ x3 y3 => implMA bsegs node nstep obsF (gw_tail g rv) x3
                            (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) y3) y2)
       y1) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi po d f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt start
         skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall
         Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8 HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  destruct (gw_dend_pre g pi po d Ez Ein Eout Hsz Hdisj Hrng) as (EO & HKx & HOS & HSEP & HIP & HKO & Hdb).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & -> &
                   Hfc & HI & [Bcr Blen] & FR & Hhead & (Hpcs & ZS1 & ZR1)).
  pose proof (gwI_eqO _ _ _ _ _ _ _ _ _ _ _ _ _ EO HI) as HI'.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof HI as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _).
  (* deflateEnd(&state->strm) *)
  rewrite (gbind_mbind _ _ (gd_end gops d)).
  pose proof (HDEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                     :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                (addr (g_self g) + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to d (gz_live g) p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia) HIP)
    as DC.
  rewrite Hcpc_d in DC.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact DC. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI' Htp). }
  { split; [exact ZS1|]. split; [exact ZR1|]. split; [reflexivity| exact (HKO _)]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros rc st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  apply implMA_gret. cbv beta.
  (* to free(out)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gw_atX 0x9b600 0x58a6c (fun a0 _ _ => a0 = wz (addr po)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply (gwA_aD g (owned f) _ _ (addr (g_self g) + GZ_OFF_STRM)).
    9: exact (gw_after 0x9b5e4 _ _ _ _ _ _ [] _ sp gp tp lo c s st st2 m m1 Σ0 Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ rc ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI' FR Hfr2 Hsp02 Hlk2 (fun _ _ => I)
                (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_OFF_STRM. lia.
    - exact Hhead.
    - intros m2 Hk2. eapply (gw_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  destruct Hat3 as (m3 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & Hcs3).
  pose proof HI3 as (_ & _ & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  destruct (gwI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI3 ltac:(left; reflexivity)) as (_ & _ & HAst3 & _).
  (* free(out) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) po (zlen (b_data (g_out g)))) as HFo.
  rewrite Hcpc_f in HFo.
  eapply implMA_callAu0.
  17: exact HT3.
  { exact HFo. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gw_site_o|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 Hvs)) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros u st4 cf4 (Σ4 & HT4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
  cbv beta.
  (* to free(in)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
              (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ4
               /\ (length (rt_live RT Σ4) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HT4)).
  { intros ms [Hpost Haft].
    eapply (gwA_pO g (owned f)
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ0 Σ4 st4 ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi)
              (addr po) start skip how eof past rst pad0 pad1 _ ms HA0 HA1 ltac:(left; reflexivity)).
    eapply (gw_RtoP 0x9b600 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m3 Σ0 Σ4 st4 ra s0 s1 s2 s3
              s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gw_after 0x9b600 _ _ _ _ _ _ [] _ sp gp tp lo c s st2 st4 m m3 Σ0 Σ2 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr4 Hsp04
                Hlk4 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec3) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m2 Hk2. eapply (gw_path_keeps m3 m2 _ _ _ Hcs3 _ Hk2). Unshelve. right. right. left. reflexivity.
    - split; lia. }
  intros ms5 c5 Hat5 HT5.
  exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ4 st4 (fun _ => True) (cfg_model cf4) c5 ra sp gp
           tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt (addr pi) (addr po) start skip how eof past rst pad0
           pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil (eq_trans Hvs4 (eq_trans Hvs2 Hvs)) Hfk
           Hcr Hlvr mat_stable_true fdfs_only_true
           ltac:(eapply asta_mono; [exact HT5|]; intros x <-; exact Hat5)).
Qed.

(** From the test on size at 0x8b098 (the handle [g] after gz_comp, the result so far [rv] in s2) to gzclose_w's
    post: the buffers, then the tail. *)
Lemma gw_restA : forall (g : G) (f : option G) (file rv CT : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop)
    (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_WRITE -> msg_ok g -> fresh_ok g ->
  in_int rv ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gw_atP 0x9b5b8 (eq (wz (addr (g_self g) + 40))) (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
       (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
        /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                  /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                  /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to)) cf ->
  implMA bsegs node nstep obsF (gbind gops (gw_bufs g) (fun _ => gw_tail g rv)) st
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hcpc_d Hcpc_c Hcpc_f Hpc_e cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file rv CT Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start
         skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmode Hmok Hfresh Hrv Hfields Hdisj Hrng HA8
         Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd HA.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1))
                ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (R _ Hin) as R'. cbn [fst snd] in R'. unfold zlen in R'. lia. }
  pose proof Hfields as (Fin & Fout & _).
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - (* no buffers: gz_error at once *)
    destruct (proj1 Hfresh Hsz0) as [_ Ezn].
    assert (EO : owned (Some g)
                 = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
    { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
      replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
    unfold gw_bufs. rewrite Hsz0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    apply implMA_gbind. apply implMA_gret. cbv beta.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
             (gw_atX 0x9b62c 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
                (wz 2147450880) (gzw rv) (addr (g_self g)) (owned f)
                ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
                sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
                (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
             cf Hms HA).
    { intros ms Hat.
      eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt inp
                                outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
      intros ms1 H1.
      eapply evt_cut; [exact (gwA_wZ g _ _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _
                                ms1 Hsz0 H1)|].
      intros ms2 H2.
      eapply gwA_wE.
      eapply gw_atP_conv; [exact EO| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_tailA g f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp
             outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil
             Hvs Hfk Hcr Hlvr Hms Hfd).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - destruct (Fin Hsz) as (pi & Ein & Einp). subst inp.
    destruct (Z.eq_dec (g_direct g) 0) as [Hdir0|Hdir].
    + (* compressing: deflateEnd, free(out), free(in) *)
      destruct (Fout (conj Hsz (or_intror Hdir0))) as (po & Eout & Eoutp). subst outp.
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      rewrite Hdir0. replace (0 =? 0) with true by reflexivity. cbv iota.
      destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
      * (* no deflate state: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
      * apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. rewrite Ein, Eout.
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
                 (gw_atX 0x9b5e4 0x9bff0 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) (gzw rv)
                    (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                    s9 s10 s11
                    (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                     /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                    (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
                    (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))
                               /\ rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM)
                                    (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                               /\ zrd (gz_live g) m1 (addr (g_self g) + GZ_OFF_STRM) d))
                 cf Hms HA).
        { intros ms Hat.
          eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                    (addr pi) (addr po) start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
          intros ms1 H1.
          eapply (gwA_wD g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9
                    s10 s11 _ nxt (addr pi)
                    (addr po) start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1 ltac:(left; reflexivity) Hsz ltac:(lia)
                    Hdir0).
          eapply gw_atP_conv; [reflexivity| exact (fun H => H)| | exact H1].
          intros m1 (Hc1 & Hz1 & Hq1). unfold gz_zstate in Hq1. rewrite Ez in Hq1. destruct Hq1 as (Hq1 & _ & _).
          exact (conj Hc1 (conj Hz1 Hq1)). }
        intros ms3 c3 Hat3 HT3.
        exact (gw_dendA g pi po d f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
                 m lo nxt start skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmok Hrv HOr Hmr Henv0
                 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd Ez Ein Eout Hsz Hdisj Hrng HA8
                 ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
      * (* an inflate state on a write handle: the model has no path here *)
        apply implMA_gbind. apply implMA_gbind. apply implMA_gbind. cbv iota. rewrite gunr_munr. apply implMA_unr.
    + (* direct: free(in) only *)
      destruct (proj2 Hfresh Hdir) as [Eout0 Ezn].
      assert (EO1 : owned (Some g)
                    = (g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                      :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
      { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ezn, Ein, Eout0.
        replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
        destruct (g_msg g) as [[p bs]|]; cbn [app]; rewrite ?app_nil_r; reflexivity. }
      unfold gw_bufs.
      replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity).
      replace (g_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hdir). cbv iota.
      apply implMA_gbind. apply implMA_gbind. apply implMA_gret. cbv beta. rewrite Ein.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc mo0 _
               (gw_atX 0x9b61c 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) (gzw rv) (addr (g_self g))
                  (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ
                   /\ (length (rt_live RT Σ) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                  (head_cells addr g nxt (addr pi) outp start skip how eof past rst pad0 pad1)
                  (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
               cf Hms HA).
      { intros ms Hat.
        eapply evt_cut; [exact (gwA_wS g _ _ sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms ltac:(lia) Hat)|].
        intros ms1 H1.
        eapply evt_cut; [exact (gwA_wI g (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5
                                  s6 s7 s8 s9 s10 s11 _ nxt
                                  (addr pi) outp start skip how eof past rst pad0 pad1 _ ms1 HA0 HA1
                                  ltac:(left; reflexivity) Hsz ltac:(lia) Hdir ltac:(lia) H1)|].
        intros ms2 H2.
        eapply (gwA_pO g (owned f)
                  ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                   :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                  sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 _ s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt (addr pi) outp
                  start skip how eof past rst pad0 pad1 _ ms2 HA0 HA1 ltac:(left; reflexivity)).
        eapply gw_atP_conv; [exact EO1| exact (fun H => H)| | exact H2]. intros m1 Hm1. exact (proj1 Hm1). }
      intros ms3 c3 Hat3 HT3.
      exact (gw_freeinA g pi (zlen (b_data (g_in g))) f file rv CT Σ0 Σ st PMc mo0 c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 c s m lo nxt (addr pi) outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmok Hrv
               HOr Hmr Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
               ltac:(eapply asta_mono; [exact HT3|]; intros x <-; exact Hat3)).
Qed.

(** ** The front: the pending seek, gz_zero, gz_comp *)

(** No head cells (a callee's entry carries the handle in [gzf] instead). *)
Lemma gw_cells_nil : forall (m1 : mem) (A : Z), 0 <= A < 2 ^ 63 -> rw_cells bsegs m1 A [].
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros m1 A H. unfold rw_cells, cells_at, bytes_at, wr_at. cbn [cells_wf cells_bytes cells_size length Z.of_nat].
  split; [split; [exact I|] |]; (split; [lia| split; [lia| intros i Hi; exfalso; lia]]).
Qed.

(** A callee's return with its memory and a0 named. *)
Lemma gw_atR_pin : forall rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (P : mem -> word -> Prop) ms,
  gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  exists m2 a0, P m2 a0
    /\ gw_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11
         (fun m' a' => m' = m2 /\ a' = a0) ms.
Proof using.
  intros rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & Hfc & HI & FR &
          Hk & HP).
  exists m2, a0. split; [exact HP|].
  exists m2, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact FR|]. split; [exact Hk| split; reflexivity].
Qed.

(** What gzclose_w does once it has called gz_comp (the result so far [rv1]): the buffers and the tail, the result
    the handle's err if gz_comp failed. *)
Definition gw_comp_k (rv1 : Z) : G * Z -> M St (option G * Z) :=
  fun y => match y with
           | (g2, r2) => gbind gops (gw_bufs g2) (fun _ => gw_tail g2 (if r2 =? -1 then g_err g2 else rv1))
           end.

(** 1.4: the ghost seek is (skip <> 0) (gz_ok): a zero ghost seek is a zero skip, and a nonzero one a nonzero skip. *)
Lemma gw_skip0 : forall g : G, gz_ok g -> g_seek g = 0 -> g_skip g = 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [apply Z.eqb_eq; exact E | discriminate Hs].
Qed.

Lemma gw_skipne : forall g : G, gz_ok g -> g_seek g <> 0 -> g_skip g <> 0.
Proof.
  intros g H Hs. unfold gz_ok in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : g_seek g = (if g_skip g =? 0 then 0 else 1) |- _ => rewrite H in Hs end.
  destruct (g_skip g =? 0) eqn:E; [exfalso; apply Hs; reflexivity | apply Z.eqb_neq; exact E].
Qed.

(** From gzclose_w's entry, a writing handle with no seek pending: the frame pushed, s0 := the state block, the
    shadow base in s1, mode and seek read behind their checks; s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_wN : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g = 0 -> Bud ->
  evt bsegs (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
               (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9b4ac m).
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Halign Hzri Hzrd Hlaws client cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof Hf1 as Hf2. destruct Hf2 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & _).
  unfold gz_head in Hhead.
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skip0 g Hgok Hseek) as Hsk0.
  pose proof (keep_intro _ Hf1) as Kf1. clear Hf1.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a1,s0,7; bnez a1 (0x9b510), the trap arm closed by UTrap from the
     section law Halign (every owned block is 8-aligned) *)
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal8. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal8.
  apply Forall_cons_iff in Hal8. destruct Hal8 as [Hal8 _]. cbn [fst] in Hal8.
  zstep. zstep. ubr Kal.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; seek = 0: to 0x8b010 *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep.
  lazymatch goal with |- context [bv_eqb ?x ?y] =>
    let Eb := fresh "Eb" in
    assert (Eb : bv_eqb x y = true) by (rewrite Hsk0; reflexivity); rewrite Eb; cbv iota end.
  (* li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  do 4 zstep.
  unfold keep in Kf1, KI.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** From gzclose_w's entry, a writing handle with a seek pending: as [gwA_wN] to the seek, then seek = 0 stored
    (GzBS/GzWalkAS's [head_storeA]), the skip's shadow byte read after it, gz_zero(state, skip). *)
Lemma gwA_wK : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (Bud : Prop),
  env_A Σ c s m (owned (Some g)) sp tp lo -> gzf s m (addr (g_self g)) (Some g) -> src_ok g ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  g_mode g = GZ_WRITE -> g_seek g <> 0 -> Bud ->
  evt bsegs (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
               s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x9b4ac m).
Proof using Hcl_errno Hclkeep Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF Halign Hzri Hzrd Hlaws client Hstk_rt cfk_of.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         Bud Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmd Hseek HB.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hf as Hf0. destruct Hf0 as [_ Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. clear Hok.
  unfold GZ_STATE_SIZE in Hhi. pose proof Hgok as Hgok0. gz_ok_parts Hgok.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Kf Hsrc Hk1)
    as Hf1.
  pose proof (gwI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (Henv1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 112). hb (addr (g_self g) + 112).
  clear Hacc.
  pose proof (keep_intro _ Hf1) as Kf1. destruct Hf1 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as Hfs. destruct Hfs as (_ & _ & _ & _ & _ & Hfskip & _).
  subst skip.
  pose proof (gw_skipne g Hgok0 Hseek) as Hsn.
  unfold gz_head in Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  clear MU WM Hk1 Kenv KART Kec Kf.
  (* beqz s0: a handle *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a1,s0,7; bnez a1 (0x9b510), the trap arm closed by UTrap from the
     section law Halign (every owned block is 8-aligned) *)
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal8. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal8.
  apply Forall_cons_iff in Hal8. destruct Hal8 as [Hal8 _]. cbn [fst] in Hal8.
  zstep. zstep. ubr Kal.
  (* the shadow base; the check on mode passes; mode = GZ_WRITE *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia. rewrite Hmd.
  do 3 zstep. first [if_lit | br K2].
  (* the check on seek passes; skip <> 0 (1.4: no store of seek; gz_zero reads skip itself) *)
  do 5 zstep. first [if_lit | br K3].
  zstep.
  zstep. br K4.
  (* mv a0,s0; jal gz_zero *)
  do 2 zstep.
  unfold keep in Kf1, KI.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf1].
Qed.

(** gz_zero's return (0x8b008), done (0): s2 := 0, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR0 : forall (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 <= A < 2 ^ 63 -> Bud -> (forall m2 a0, P m2 a0 -> a0 = gzw 0 /\ Pm m2) ->
  gw_atR 0x9b528 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt bsegs (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK) A O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud [] Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of cfk_of.
  intros A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Pm P ms HA HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hpm]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hpm) as Kpm. clear Hpm.
  (* li a1,-1; beq a0,a1: not taken; li s2,0; li a1,4; mv a0,s0; jal gz_comp *)
  zstep. zstep. first [if_lit | br K1].
  do 4 zstep.
  unfold keep in KI, Kpm.
  change (gzw Z_OK) with (gzw 0). rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; exact HA| exact Kpm].
Qed.

(** gz_zero's return (0x8b008), failed (-1): s2 := the handle's err, gz_comp(state, Z_FINISH). *)
Lemma gwA_zR1 : forall (g1 : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St)
    (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (P : mem -> word -> Prop) ms,
  In (g_self g1, GZ_STATE_SIZE) O -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw (-1) /\ gzf st m2 A (Some g1)) ->
  gw_atR 0x9b528 (wz 2147450880) s2v A O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 P ms ->
  evt bsegs (gw_atX 0x9b584 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw (g_err g1)) A O0 O sp
               gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud []
               (fun m3 => gzf st m3 A (Some g1))) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g1 A O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud P ms Hself HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  destruct (HP m2 a0 Hr) as [Ea0 Hf2]. clear Hr. rewrite gzw_wz in Ea0. subst a0.
  pose proof Hf2 as Hf3. destruct Hf3 as [[Hfile Hrel] Hok]. cbn in Hfile. subst A.
  destruct (Hok g1 eq_refl) as [Hgok [Hnz Hhi]]. clear Hok. unfold GZ_STATE_SIZE in Hhi.
  gz_ok_parts Hgok.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g1) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g1) + 120). hb (addr (g_self g1) + 120).
  clear Hacc.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hh & _).
  unfold gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hf2) as Kf2. clear Hf2.
  (* li a1,-1; beq a0,a1: taken, to 0x8b040; the check on err passes; s2 := err *)
  zstep. zstep. first [if_lit | br K1].
  do 5 zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia.
  (* li a1,4; mv a0,s0; jal gz_comp *)
  do 3 zstep.
  unfold keep in KI, Kf2.
  rewrite gzw_wz.
  apply evt_done. unfold gw_atX. do 18 eexists. split; [reflexivity|].
  split; [split; reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [apply gw_cells_nil; lia| exact Kf2].
Qed.

(** gz_comp's return (0x8b020 from the call after s2 := 0, or 0x8b064 from the one after s2 := err): s2 := the
    handle's err if it failed; the check on size passes; to the test on size at 0x8b098. *)
Lemma gwA_cR : forall (g2 : G) (rac r2 rv : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop)
    ms,
  rac = 0x9b540 \/ rac = 0x9b584 -> (r2 = 0 \/ r2 = -1) -> In (g_self g2, GZ_STATE_SIZE) O ->
  0 < addr (g_self g2) -> addr (g_self g2) + 248 < 2 ^ 63 -> in_int (g_err g2) -> Bud ->
  (forall m2 a0, P m2 a0 -> a0 = gzw r2
     /\ rw_cells bsegs m2 (addr (g_self g2)) (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
     /\ Pm m2) ->
  gw_atR rac (wz 2147450880) (gzw rv) (addr (g_self g2)) O0 O [] sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4
    s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gw_atP 0x9b5b8 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880)
               (gzw (if r2 =? -1 then g_err g2 else rv)) (addr (g_self g2)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o
               s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv Hfk_d Hfk_e Hfk_c Hfk_z lv_of fk_of AF cfk_of.
  intros g2 rac r2 rv O0 O sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms Hrac Hr2 Hself HA0 HA1 Her HB HP
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          _ & Hr).
  unfold in_int in Her.
  destruct (HP m2 a0 Hr) as (Ea0 & Hhd & Hpm). clear Hr. rewrite gzw_wz in Ea0. subst a0.
  destruct (gwI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g2) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g2) + 40). hb (addr (g_self g2) + 40).
  rd Hacc m2 (addr (g_self g2) + 120). hb (addr (g_self g2) + 120).
  clear Hacc.
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  pose proof (keep_intro _ Hpm) as Kpm. clear Hpm.
  destruct Hrac as [-> | ->]; destruct Hr2 as [-> | ->].
  - (* from 0x8b020, done: li a1,-1; beq: not taken; the check on size *)
    change (if 0 =? -1 then g_err g2 else rv) with rv.
    zstep. zstep. first [if_lit | br K1].
    do 5 zstep. first [if_lit | br K2].
    unfold keep in KI, Khd, Kpm.
    apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
    split; [exact FR|]. split; [exact Khd| exact Kpm].
  - (* from 0x8b020, failed: beq taken, to 0x8b06c; s2 := err; the check on size *)
    change (if -1 =? -1 then g_err g2 else rv) with (g_err g2).
    zstep. zstep. first [if_lit | br K1].
    do 5 zstep. first [if_lit | br K2].
    zstep. rewrite sx32_wz by lia.
    do 5 zstep. first [if_lit | br K3].
    unfold keep in KI, Khd, Kpm. rewrite gzw_wz.
    apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
    split; [exact FR|]. split; [exact Khd| exact Kpm].
  - (* from 0x8b064, done: li a1,-1; bne: taken, to 0x8b028; the check on size *)
    change (if 0 =? -1 then g_err g2 else rv) with rv.
    zstep. zstep. first [if_lit | br K1].
    do 5 zstep. first [if_lit | br K2].
    unfold keep in KI, Khd, Kpm.
    apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
    split; [exact FR|]. split; [exact Khd| exact Kpm].
  - (* from 0x8b064, failed: bne not taken; s2 := err; the check on size *)
    change (if -1 =? -1 then g_err g2 else rv) with (g_err g2).
    zstep. zstep. first [if_lit | br K1].
    do 5 zstep. first [if_lit | br K2].
    zstep. rewrite sx32_wz by lia.
    do 5 zstep. first [if_lit | br K3].
    unfold keep in KI, Khd, Kpm. rewrite gzw_wz.
    apply evt_done. unfold gw_atP. do 19 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
    split; [exact FR|]. split; [exact Khd| exact Kpm].
Qed.

(** From gz_comp's entry (handle [g1] at [A], the result so far [rv1] in s2; the budget so far leaves gz_comp's
    credit and live chunks and gz_error's) to gzclose_w's post: gz_comp(state, Z_FINISH) by [gz_comp_stmtA] (the
    pending input is the state's own, so no caller buffer), the handle's err if it failed, then the buffers and the
    tail ([gw_restA]). *)
Lemma gw_compA : forall (g1 : G) (A rac : Z) (f : option G) (file rv1 CT : Z) (Σ0 Σ1 : rts RT) (st1 : St)
    (PMc : Model -> Prop) (mo0 : Model) (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z),
  rac = 0x9b540 \/ rac = 0x9b584 -> addr (g_self g1) = A -> A mod 8 = 0 ->
  g_mode g1 = GZ_WRITE -> fresh_ok g1 -> msg_ok g1 -> out_ok g1 -> src_ok g1 -> room_ok g1 -> in_int rv1 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ1 = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ1 (WalkB.pin PMc mo0)
    (gw_atX rac 0x9a984 (fun a0 a1 _ => a0 = wz A /\ a1 = wz 4) (wz 2147450880) (gzw rv1) A (owned f) (owned (Some g1))
       sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ1
        /\ (length (rt_live RT Σ1) + lv_of FGz_comp + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
       [] (fun m1 => gzf st1 m1 A (Some g1))) cf ->
  implMA bsegs node nstep obsF (gbind gops (gz_comp gops gfuel g1 Z_FINISH) (gw_comp_k rv1)) st1
    (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hphi HKC HC Hcr_e Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g1 A rac f file rv1 CT Σ0 Σ1 st1 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo Hrac
         EA HA8 Hmw1 Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 Hrv1 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms Hfd
         HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  assert (Erac : ret_pc (wz rac) = wz rac) by (destruct Hrac as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
  destruct (asta_eq RT Σ1 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & [-> ->]
                   & Hfc & HI & [Bcr Blen] & FR & _ & Hf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  pose proof (af_sp0_range RT AF Σ1 m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] Hok1]. destruct (Hok1 g1 eq_refl) as [Hgok1 _].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  assert (Hain1 : s_ain (g_strm g1) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|N0]; [lia|].
    destruct (Z.eq_dec (g_size g1) 0) as [Es|Ns]; [destruct (proj1 Hfresh1 Es) as [Ea _]; lia|].
    destruct (Hsrc1 N0) as [off Eoff].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & _ & _ & _ & Hmem1 & _).
    destruct Hmem1 as (_ & _ & Hus & _). specialize (Hus N0). rewrite Eoff in Hus.
    specialize (Hroom1 Ns N0). unfold in_off in Hroom1. rewrite Eoff in Hroom1. lia. }
  assert (Hcn : cr_compaN C KC phi PHI0 (cr_of FGz_init) g1 <= cr_compa C KC phi PHI0 (cr_of FGz_init) g1).
  { unfold cr_compaN, cr_compa. pose proof (cr_compN_le C KC phi HC HKC g1).
    assert (0 <= g_skip g1) by (unfold gz_ok in Hgok1; repeat match goal with H : _ /\ _ |- _ => destruct H end; lia).
    lia. }
  (* gz_comp(state, Z_FINISH) *)
  pose proof (Hcomp g1 A Z_FINISH 0) as HCo. rewrite Hpc_c in HCo.
  rewrite (gbind_mbind _ _ (gz_comp gops gfuel g1 Z_FINISH)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HCo; [unfold Z_FINISH, Z_BLOCK; lia | exact Hmw1 | exact Hfresh1 | exact Hmsg1 | exact Hout1 | exact Hain1]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hf1| reflexivity]|]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0)|].
    split.
    - intros bs off ua Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate.
    - split; [| exact Hec1]. intros bs off Eu Ha. destruct (Hsrc1 Ha) as [off' Eo]. rewrite Eo in Eu. discriminate. }
  { (* the pending input is in the state's own buffer: no caller buffer *)
    cbv beta. destruct (s_src (g_strm g1)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsrc1 ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros [g2 r2] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  unfold gw_comp_k. cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after rac _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s st1 st2 m m1 Σ0 Σ1
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g2, r2) ms Erac Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ H => H) HXf3 (fun _ _ _ HR => _) Hpost Haft) as Hat2.
  { cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  apply gw_atR_pin in Hat2. destruct Hat2 as (m2 & b0 & HR2 & Hat2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr02 & Hsz2 & Hxp2 & Hs0r2 & Hdir2
                   & Hs02).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile2 Hrel2] Hok2]. cbn in Hfile2.
  destruct (Hok2 g2 eq_refl) as [Hgok2 [Hnz2 Hhi2]]. unfold GZ_STATE_SIZE in Hhi2.
  destruct Hrel2 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                     p1 & p2 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Hmem2 as (_ & _ & _ & Hpm2 & _).
  pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpc8 &
                       _).
  assert (Hcs2 : GzContracts.cstr bsegs m2 (addr (fst (g_path g2))) (snd (g_path g2))) by exact (conj (proj1 Hpm2) Hpc8).
  pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
  destruct Hwb2 as (Emd2 & Efd2 & _).
  assert (Hb2 : 0 <= cr_back C KC phi g2) by exact (gz_Phi_nonneg C KC phi HC HKC Hphi g2 ltac:(lia) ltac:(lia)).
  rewrite Hfile2 in Hhead2, Hzs2, Hz2, Hat2.
  (* to the test on size *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
           (gw_atP 0x9b5b8 (eq (wz (addr (g_self g2) + 40))) (wz 2147450880) (gzw (if r2 =? -1 then g_err g2 else rv1))
              (addr (g_self g2)) (owned f) (owned (Some g2)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8
              s9 s10 s11
              (rt_credit RT Σ0 - CT + cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) + lv_of FGz_error <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
              (head_cells addr g2 nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m3 => GzContracts.cstr bsegs m3 (addr (fst (g_path g2))) (snd (g_path g2))
                         /\ rw_cells bsegs m3 (addr (g_self g2) + GZ_OFF_STRM)
                              (zs_head ni (s_ain (g_strm g2)) ti no ao to p1 p2)
                         /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m3 (addr (g_self g2) + GZ_OFF_STRM) g2 ti
                              to))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
  { intros ms' <-.
    apply (gwA_cR g2 rac r2 rv1 (owned f) (owned (Some g2)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 _ nxt inp outp start skip how eof past rst pad0 pad1 _ (fun m' a' => m' = m2 /\ a' = b0) ms
             Hrac Hr02 ltac:(left; reflexivity) ltac:(lia) ltac:(lia) ltac:(unfold in_int; lia)).
    - split.
      + assert (Hbn : 0 <= cr_backN C KC phi g2).
        { assert (Hph : 0 <= gz_phi phi g2) by (apply gz_phi_nonneg; exact Hphi).
          assert (Hid : 0 <= gz_ind g2 <= 1) by (apply gz_ind_range).
          assert (Hs2 : 0 <= s_ain (g_strm g2)) by lia.
          unfold cr_backN, gz_PhiN.
          assert (0 <= C * (s_ain (g_strm g2) + gz_phi phi g2)) by (apply Z.mul_nonneg_nonneg; lia).
          assert (0 <= KC * gz_ind g2) by (apply Z.mul_nonneg_nonneg; lia).
          lia. }
        lia.
      + lia.
    - intros m' a' [-> ->]. split; [exact Eb0|]. split; [exact Hhead2|].
      split; [exact Hcs2|]. split; [exact Hzs2| exact Hz2].
    - exact Hat2. }
  intros ms3 c3 Hat3 HT3.
  apply (gw_restA g2 f file (if r2 =? -1 then g_err g2 else rv1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra sp
           gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip ni no ti to how eof past rst ao
           pad0 pad1 p1 p2 ltac:(lia) ltac:(lia) Hgok2 ltac:(rewrite Emd2; exact Hmw1) Hmsg2 Hfresh2
           ltac:(destruct (r2 =? -1); unfold in_int; lia) Hfields2 Hdisj2 Hrng2 ltac:(rewrite <- Hfile2; exact HA8)
           Henv0 Htp ltac:(rewrite Efd2; exact Hwr0) Hlo Hsp Hcall Hceil (eq_trans Hvs2 Hvs) Hfk Hcr Hlvr
           mat_stable_true fdfs_only_true).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** From gz_zero's entry (the seek cleared, the frame pushed) to gzclose_w's post: gz_zero(state, skip) by
    [gz_zero_stmtA], then gz_comp from either of its returns ([gw_compA]).  Clearing the seek moves its zeros from
    the potential to gz_zero's bytes, so gz_zero costs gzflush's share of the credit (as in gzflush). *)
Lemma gw_zeroA : forall (g : G) (f : option G) (file CT : Z) (Σ0 : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (cf : config) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z),
  f = Some g -> api_ok f -> gz_room f 0 -> g_mode g = GZ_WRITE -> g_seek g <> 0 -> gz_ok g ->
  addr (g_self g) mod 8 = 0 ->
  env c s m (owned f) sp tp lo -> tp = wz TP_A -> wr_ok s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_w -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_w <= FRAMES_MAX)%nat ->
  CT = cr_flusho C KC phi PHI0 (cr_of FGz_init) f + cr_of FGz_error -> CT <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_w) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ0 (WalkB.pin PMc mo0)
    (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880) s2
       (addr (g_self g)) (owned f) (owned (Some g)) sp gp tp lo c s m Σ0 Σ0 s ra s0 s1 s2 s3 s4 s5 s6 s7
       s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_zero gops gfuel g)
       (fun x => match x with
                 | (g1, r1) => gbind gops (gz_comp gops gfuel g1 Z_FINISH)
                                 (gw_comp_k (if r1 =? -1 then g_err g1 else Z_OK))
                 end))
    s (gw_Q f file CT Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z cfk_of cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret.
  intros g f file CT Σ0 PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo -> Hapi Hroom Hmw Hsk0
         Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk ECT Hcr Hlvr Hms Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gw_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  assert (Hrm : x_pos (g_x g) + g_skip g <= POS_MAX).
  { pose proof (Hroom g eq_refl) as Hr. replace (g_seek g =? 0) with false in Hr
      by (symmetry; apply Z.eqb_neq; exact Hsk0). cbv iota in Hr. lia. }
  pose proof (gw_skipne g Hgok Hsk0) as Hskn.
  pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri) as Hal0.
  assert (Hskc : gz_skp g = g_skip g).
  { unfold gz_skp. replace (g_seek g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsk0). reflexivity. }
  assert (Hzc : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  assert (Hzc2 : cr_zeroa C KC phi PHI0 (cr_of FGz_init) g + cr_alloc C PHI0 (cr_of FGz_init) g + KC
                 <= cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g)).
  { erewrite cr_flusho_write by (first [assumption | congruence]). unfold cr_flusha.
    rewrite cr_zeroa_counted by exact Hskc. pose proof HKC. lia. }
  destruct (asta_eq RT Σ0 _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & ->
                   & Hfc & HI & _ & FR & _ & Hgzf1).
  pose proof HI as (_ & Hfr1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  (* gz_zero(state, skip) *)
  pose proof (Hzero g (addr (g_self g))) as HZ. rewrite Hpc_z in HZ.
  rewrite (gbind_mbind _ _ (gz_zero gops gfuel g)).
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { apply HZ; [lia | exact Hmw | exact Hrm | exact Hfresh | exact Hmsg | exact Hout | exact Hsrc | exact Hroom0]. }
  { exact (gwI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [split; [exact Hgzf1| reflexivity]|].
    split; [exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr1 Hwr0) | exact Hec1]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gwI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. lia. }
  { lia. }
  { lia. }
  { lia. }
  intros [g1 r1] st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta in Hcr2. cbn [fst] in Hcr2.
  cbv beta iota.
  destruct (asta_eq RT Σ2 _ _ cf2 HT2) as (ms & [Hpost Haft] & HAe2).
  unshelve epose proof (gw_after 0x9b528 _ _ _ _ _ (fun r : G * Z => owned (Some (fst r))) ERRNO_IV [] sp gp tp lo c s s st2 m m1 Σ0 Σ0
                Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ (g1, r1) ms
                ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr2 Hsp02 Hlk2
                (fun _ o => o) (fun b a => ltac:(pose proof (af_sp0_range RT AF _ _ HART1) as Hsp0r; unfold SEGTOP_A in Hsp0r; unfold ERRNO_IV, TP_A; cbn [outside]; split; [lia | exact I])) _ Hpost Haft) as Hat2.
  { intros m2 a0 Hf HR. cbv beta in HR. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. }
  pose proof Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & _ & _ &
                      _ & _ & _ & HR2).
  cbv beta in HR2. cbn [fst snd] in HR2.
  destruct HR2 as (((Eb0 & Hgzf2) & Hfresh1 & Hmsg1 & Hout1) & Hwb1 & Hused1 & Hr01 & Hdir1 & Hxp1 & Hxp1' & Hsz1 & _ &
                   _ & Hs01).
  pose proof Hgzf2 as Hgzf2c. destruct Hgzf2c as [[Hfile1 _] Hok1]. cbn in Hfile1.
  destruct (Hok1 g1 eq_refl) as [Hgok1 [Hnz1 Hhi1]]. unfold GZ_STATE_SIZE in Hhi1.
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hwb1 as (Emd1 & Efd1 & (Hsr1 & _)).
  destruct (Hsr1 Hsrc Hroom0) as [Hsrc1 Hroom1].
  (* gz_comp's gz_init part is no more than the entry handle's *)
  assert (Hal1 : cr_alloc C PHI0 (cr_of FGz_init) g1 <= cr_alloc C PHI0 (cr_of FGz_init) g).
  { apply (cr_alloc_le C PHI0 HC HPHI0 (cr_of FGz_init) g g1 Hcri). exact Hsz1. }
  assert (Hcc : cr_compa C KC phi PHI0 (cr_of FGz_init) g1
                <= cr_alloc C PHI0 (cr_of FGz_init) g + cr_back C KC phi g1 + KC).
  { unfold cr_compa. pose proof (cr_comp_le C KC phi HKC g1). lia. }
  assert (Bud1 : rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat) by (split; lia).
  destruct Hr01 as [Er | Er]; subst r1.
  - (* gz_zero done: s2 := 0, gz_comp from 0x8b01c *)
    change (if 0 =? -1 then g_err g1 else Z_OK) with Z_OK.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw Z_OK) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR0 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1 s2
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ ms ltac:(lia)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x9b540 (Some g) file Z_OK CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2) c3 ra
             sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
  - (* gz_zero failed: s2 := err, gz_comp from 0x8b060 *)
    change (if -1 =? -1 then g_err g1 else Z_OK) with (g_err g1).
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) (eq ms)
             (gw_atX 0x9b584 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880)
                (gzw (g_err g1)) (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m Σ0 Σ2 st2 ra s0
                s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (rt_credit RT Σ0 - CT + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g1 <= rt_credit RT Σ2
                 /\ (length (rt_live RT Σ2) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ0) + lv_of FGzclose_w)%nat)
                [] (fun m3 => gzf st2 m3 (addr (g_self g)) (Some g1)))
             cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HAe2)).
    { intros ms' <-.
      eapply (gwA_zR1 g1 (addr (g_self g)) (owned (Some g)) (owned (Some g1)) sp gp tp lo c s m m1 Σ0 Σ2 st2 ra s0 s1
                s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ ms ltac:(left; reflexivity)).
      3: exact Hat2.
      - exact Bud1.
      - intros m' a' Hr'. destruct Hr' as (((E' & Hg') & _) & _). exact (conj E' Hg'). }
    intros ms3 c3 Hat3 HT3.
    apply (gw_compA g1 (addr (g_self g)) 0x9b584 (Some g) file (g_err g1) CT Σ0 Σ2 st2 (fun _ => True) (cfg_model cf2)
             c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(right; reflexivity) (eq_sym Hfile1) HA8
             ltac:(rewrite Emd1; exact Hmw) Hfresh1 Hmsg1 Hout1 Hsrc1 Hroom1 ltac:(unfold in_int; lia) Henv0 Htp
             ltac:(rewrite Efd1; exact Hwr0) Hlo Hsp Hcall Hceil Hvs2 Hfk Hcr Hlvr mat_stable_true fdfs_only_true).
    eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

Theorem gzclose_w_okA : gzclose_w_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree HDEND Hcomp Hzero HPHI0 Hphi HKC HC Hcr_e Hcri Hlv Hfk_d Hfk_e Hfk_c Hfk_z Hnobs AF Hwr_frame Halign Hzri Hzrd Hlaws client Hstk_rt Hstk_cl Hstk_f Hstk_d Hstk_e Hstk_c Hstk_z Hcpc_d Hcpc_c Hcpc_f Hpc_e Hpc_c Hpc_z Hpc cfk_of cstack_of cpc_of gunr_munr gbind_mbind gret_mret.
  unfold gzclose_w_stmtAr, call_contract_Ar. intros f file Hroom Hmode Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  destruct f as [g|].
  2: { (* NULL: Z_STREAM_ERROR *)
       change (gzclose_w gops gfuel None) with (gret gops ((None : option G), Z_STREAM_ERROR)).
       rewrite gret_mret.
       apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
                (gw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s) cf
                Hms HAp).
       - intros ms <-. exact (gwA_wexit file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall).
       - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
         exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
         split; [reflexivity|]. split; [cbv beta; cbn [fst cr_backo cr_flusho]; lia|].
         split; [reflexivity|]. split; [reflexivity|]. split; [lia| exact (live_keep_refl _ _ _)]. }
  pose proof (Hmode g eq_refl) as Hmw.
  destruct Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file a0.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi. clear Hok.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as Hal. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hal.
  apply Forall_cons_iff in Hal. destruct Hal as [HA8 _].
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
  pose proof (Hwok g eq_refl Hmw) as Hwr0.
  unfold gzclose_w.
  replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hmw; reflexivity). cbv iota.
  unfold gz_seek_pending.
  destruct (Z.eq_dec (g_seek g) 0) as [Hsk0|Hsk0].
  - (* no seek pending: gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with false by (rewrite (gw_skip0 g Hgok Hsk0); reflexivity). cbv iota.
    rewrite (gbind_mbind _ _ (gret gops (g, 0))), (gret_mret _ (g, 0)). apply implMA_mret_bind. cbv beta iota zeta.
    change (0 =? -1) with false. cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x9b540 0x9a984 (fun a0 a1 _ => a0 = wz (addr (g_self g)) /\ a1 = wz 4) (wz 2147450880) (gzw Z_OK)
                (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11
                (rt_credit RT Σ - (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
                 + cr_of FGz_error + cr_compa C KC phi PHI0 (cr_of FGz_init) g <= rt_credit RT Σ
                 /\ (length (rt_live RT Σ) + lv_of FGz_comp + lv_of FGz_error
                     <= length (rt_live RT Σ) + lv_of FGzclose_w)%nat)
                [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      apply (gwA_wN g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ _ Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0).
      pose proof (cr_compa_le_flush C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) g Hcri). split; lia.
    + intros ms' c' Hat1 HA1.
      apply (gw_compA g (addr (g_self g)) 0x9b540 (Some g) (addr (g_self g)) Z_OK
               (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error) Σ Σ s PMc (cfg_model cf) c' ra sp
               gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ltac:(left; reflexivity) eq_refl HA8 Hmw Hfresh Hmsg
               Hout Hsrc Hroom0 ltac:(unfold in_int, Z_OK; lia) Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil eq_refl Hfk Hcr Hlvr
               Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
  - (* a seek pending: seek = 0; gz_zero(state, skip); gz_comp(state, Z_FINISH) *)
    replace (negb (g_skip g =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact (gw_skipne g Hgok Hsk0)).
    cbv iota.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (gw_atX 0x9b528 0x99320 (fun a0 _ _ => a0 = wz (addr (g_self g))) (wz 2147450880)
                s2 (addr (g_self g)) (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2
                s3 s4 s5 s6 s7 s8 s9 s10 s11 True [] (fun m1 => gzf s m1 (addr (g_self g)) (Some g)))
             cf Hms HAp).
    + intros ms <-.
      exact (gwA_wK g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ True Henv Hf Hsrc Hlo HART Hcall Hfc Hec Hmw Hsk0 I).
    + intros ms' c' Hat1 HA1.
      apply (gw_zeroA g (Some g) (addr (g_self g)) (cr_flusho C KC phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error)
               Σ PMc (cfg_model cf) c' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo eq_refl Hapi Hroom Hmw
               Hsk0 Hgok HA8 Henv0 Htp Hwr0 Hlo Hsp Hcall Hceil Hfk eq_refl Hcr Hlvr Hms Hfd).
      eapply asta_mono; [exact HA1|]. intros x <-. exact Hat1.
Qed.

End GzCloseW.
