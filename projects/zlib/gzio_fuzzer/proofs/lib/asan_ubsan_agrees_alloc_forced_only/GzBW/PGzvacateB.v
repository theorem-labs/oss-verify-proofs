(* SPDX-License-Identifier: MIT *)
(** * GzBW.PGzvacateB: zlib 1.4's gz_vacate on gzio's both image, the walk

    [gz_vacate_okA : GzVacateB.gz_vacate_stmtA]: gz_vacate (B 0x9a49c, an 80-byte frame saving ra and s0..s7 at
    sp - 72 on; the slot at sp - 80 unused).  Every field access is behind its ASan check (the state block is a live,
    addressable chunk), and the UBSan checks (the handle's alignment, next_in + avail_in and in + size not wrapping)
    fail on no rep: the walk decides each from the handle's ranges.
    - next_in NULL (the rep allows it only with nothing pending, offset 0): 0, as the model's first test.
    - next_in + avail_in <= in + size: 0 (the model's first test, next_in = in + off).
    - otherwise gz_comp(state, Z_NO_FLUSH) ([gz_comp_stmt2A], a section hypothesis); its post leaves no input, so the
      reload of avail_in is 0, next_in = in, and 0: the model's second test; the memmove arm is not reached.
    The credit: the call's [cr_compN] and refund [cr_backN] pass through; with no call, [cr_compN g] covers
    [cr_backN g] ([K >= 0]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB KitB WalkB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB GzWriteCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzVacateB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** lwu of a word below 2^32. *)
Lemma vac_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** A signed byte 0 (an [lb] of a zero shadow byte) is the zero word. *)
Lemma vac_sxb0 : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Section Gzvacate.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpcc : pc_of FGz_comp = 0x9a984.
(** gz_comp's stack need covers the runtime's (its own interceptor calls), as PGzzeroB's [Hstk_rt]. *)
Hypothesis Hstk_rt : RT_STACK <= stack_of FGz_comp.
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
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
(** The credit terms' parameters (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z).
Hypothesis HKC : 0 <= KC.

(** The callee by its statement. *)
Hypothesis Hcomp : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gz_relA := (GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation compN := (cr_compN C KC phi).
Local Notation backN := (cr_backN C KC phi).

(** The stack lies above errno's cell. *)
Lemma vac_errno_above : forall (Σ : rts RT) (m : mem) (x : Z), ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= x ->
  outside ERRNO_IV x.
Proof using AF.
  intros Σ m x HA Hx. pose proof (af_sp0_range RT AF Σ m HA) as Hr.
  unfold ERRNO_IV, TP_A, SEGTOP_A in *. cbn [outside]. split; [lia| exact I].
Qed.

(** A live chunk misses errno's cell. *)
Lemma vac_errno_far : forall (Σ : rts RT) (m : mem) (p n : Z), ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  TP_A - 160 <= p \/ p + n <= TP_A - 164.
Proof using AF.
  intros Σ m p n HA Hin. pose proof (af_live_range RT AF Σ m _ _ HA Hin) as (_ & _ & Hr).
  unfold SEGTOP_A, TP_A in *. lia.
Qed.

(** gz_vacate's result, [gz_vacate_stmtA]'s text, for the entry handle [g]. *)
Definition vac_R (g : G) (file : Z) : G * bool -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_w file (fst r, if snd r then 1 else 0) s' m' a0' /\ snd r = false
                     /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g /\ g_size (fst r) = g_size g
                     /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_direct (fst r) = g_direct g
                     /\ (exists off, s_src (g_strm (fst r)) = SrcIn off)
                     /\ in_off (fst r) + s_ain (g_strm (fst r)) <= g_size (fst r)
                     /\ ((fst r = g /\ in_off g + s_ain (g_strm g) <= g_size g)
                         \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))
                     /\ errno_cellA m'.

(** gz_vacate's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition vac_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (g : G) (file : Z) (r : G * bool) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 c s m lo ERRNO_IV [] (fun r0 : G * bool => owned (Some (fst r0))) (vac_R g file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** gz_vacate's post as a model continuation's [Q] (from the entry's runtime state [Σ0]). *)
Definition vac_Q (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (g : G) (file : Z) : G * bool -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (vac_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - compN g + backN (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + 0)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

(** The saved registers' cells (at sp - 72: s7 at 8(sp) up to ra at 72(sp)). *)
Definition vsv (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** gz_vacate's frame (entry [sp]; the saved registers' cells [sv] at sp - 72, the unused slot [j0] at sp - 80) and
    the handle [gh] at runtime state [Σc], state [st] and memory [mm], from the entry's [Σ0]: what holds at every
    point of its body between calls. *)
Definition VIA (sp tp : word) (sv : list cell) (c : Cl) (s : St) (m : mem) (lo file : Z) (g : G)
    (Σ0 Σc : rts RT) (gh : G) (st : St) (mm : mem) (j0 : list byte) : Prop :=
  env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some gh)) (wz (bv_unsigned sp + -80)) tp lo
  /\ frame c s st m mm sp ERRNO_IV
  /\ rw_cells bsegs mm (bv_unsigned sp + -80) [CB 8 j0]
  /\ rw_cells bsegs mm (bv_unsigned sp + -72) sv
  /\ file = addr (g_self gh) /\ g_mode gh = GZ_WRITE
  /\ gz_relA mm file gh /\ gz_ok gh /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh
  /\ ART RT Σc mm /\ mem_inv bsegs mm /\ stk bsegs mm lo (bv_unsigned sp + -80)
  /\ rt_frames RT Σc = rt_frames RT Σ0 /\ rt_sp0 RT Σc = rt_sp0 RT Σ0
  /\ (rt_vsh RT Σc = rt_vsh RT Σ0 /\ bv_unsigned sp <= rt_ceil RT Σ0)
  /\ (length (rt_live RT Σc) <= length (rt_live RT Σ0))%nat
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σc) (owned (Some g)) (owned (Some gh))
  /\ errno_cellA mm.

(** What gz_vacate's result keeps of its entry handle (the statement's post, less the C value and errno). *)
Definition vkeep (g gh : G) : Prop :=
  w_back g gh /\ gz_used gh = gz_used g /\ g_size gh = g_size g /\ x_pos (g_x gh) = x_pos (g_x g)
  /\ g_direct gh = g_direct g /\ (exists off, s_src (g_strm gh) = SrcIn off)
  /\ in_off gh + s_ain (g_strm gh) <= g_size gh
  /\ ((gh = g /\ in_off g + s_ain (g_strm g) <= g_size g) \/ (s_ain (g_strm gh) = 0 /\ s_src (g_strm gh) = SrcIn 0)).


(** The epilogue at 0x9a5d4 (li a0,0; ra, s0..s7 back; the frame popped; the return). *)
Lemma vac_exit : forall (g gh : G) (file : Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm : mem) (lo : Z)
    (j0 : list byte)
    (r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo ->
  VIA sp tp (vsv ra s0 s1 s2 s3 s4 s5 s6 s7) c s m lo file g Σ0 Σc gh st mm j0 ->
  frm0 fc -> vkeep g gh ->
  lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  evt bsegs (vac_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file (gh, false) st)
    (MS (mkR r0 (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x9a594) fc None mm (seg_rom bsegs)).
Proof using Hlaws.
  intros g gh file Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm lo j0 r0 t0 t1 t2 x0 x1 a0 a1
         a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 F fc Henv0
         ((Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & FRt & FRs & Efile & Emode' & Hrel' & Hok' & Hfresh' & Hmsg'
          & Houtk' & HART & Hmi & Hstk & _ & _ & _ & _ & _ & Herrno)
         Hfc (Hwb & Eu & Esz & Ep & Edir & Hsrc & Hfit & Hflat) Hlo Hsp63 Hnz Hhi.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FRt) as Hst1. cbn [cells_size csize Nat.add] in Hst1.
  change (Z.of_nat 8) with 8 in Hst1.
  replace (bv_unsigned sp + -80 + 8) with (bv_unsigned sp + -72) in Hst1 by lia.
  pose proof (stk_of_rw_cells bsegs _ _ _ FRs) as Hst2. unfold vsv in Hst2.
  cbn [cells_size csize Nat.add] in Hst2. change (Z.of_nat 72) with 72 in Hst2.
  replace (bv_unsigned sp + -72 + 72) with (bv_unsigned sp) in Hst2 by lia.
  pose proof (stk_merge bsegs mm _ _ _ Hst1 Hst2 ltac:(lia)) as Hsfr. clear Hst1 Hst2 FRt.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  unfold vsv in FRs.
  do 12 zstep.
  unfold keep in Ksfr, Kenv, KART, Kstk, Krel.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st mm _ sp _ tp lo s m _ Kenv Henv0); [rewrite Hs80; lia| rewrite Hs80; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr'|]. split; [apply keeps_nil|].
    unfold vac_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      - split; [exact Efile| exact Krel].
      - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE in *; lia]]. }
    split; [reflexivity|].
    split; [exact Hwb|]. split; [exact Eu|]. split; [exact Esz|]. split; [exact Ep|]. split; [exact Edir|].
    split; [exact Hsrc|]. split; [exact Hfit|]. split; [exact Hflat| exact Herrno].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs mm lo (bv_unsigned sp + -80) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** A return: from a config whose machine state runs to the epilogue's post. *)
Lemma vac_ret : forall (g gh : G) (file : Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m : mem) (lo : Z)
    (PMc : Model -> Prop) (mo0 : Model) (Pm : machine_state -> Prop) (cf : config),
  rt_frames RT Σc = rt_frames RT Σ0 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 -> rt_vsh RT Σc = rt_vsh RT Σ0 ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ0))%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σc) (owned (Some g)) (owned (Some gh)) ->
  rt_credit RT Σ0 - compN g + backN gh <= rt_credit RT Σc ->
  mat_stable PMc -> ASTA RT Σc (pin PMc mo0) Pm cf ->
  (forall ms, Pm ms -> evt bsegs (vac_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file
                                    (gh, false) st) ms) ->
  implMA bsegs node nstep obsF (mret (gh, false)) st
    (vac_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file) cf.
Proof using AF.
  intros g gh file Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m lo PMc mo0 Pm cf Efr Esp0 Evsh
         Hlvc Hlkc Hcr HM HA Hev.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σc PMc mo0 Pm _ cf HM HA Hev).
  intros c' H. destruct (asta_unpin RT Σc PMc mo0 _ c' H) as [HA' _].
  exists Σc. split; [exact (asta_true RT Σc PMc _ c' HA')|].
  split; [exact Efr|]. split; [cbn [fst]; exact Hcr|].
  split; [exact Esp0| split; [exact Evsh| split; [lia| exact Hlkc]]].
Qed.

(** The prologue, from the entry to 0x9a4ec (before next_in's load): the frame and the saves; the handle's
    alignment (UBSan, decided by [Halign]); the shadow base; next_in's shadow check. *)
Lemma vac_pro : forall (g : G) (file : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  errno_cellA m -> g_mode g = GZ_WRITE -> src_ok g -> fresh_ok g -> msg_ok g -> out_ok g ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  gzf s m file (Some g) ->
  lo + 80 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  evt bsegs
    (fun ms => exists (m0 : mem) (j0 : list byte) (x1 : word),
       ms = MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (file + 136)) s1 (wz file) x1 a2 a3 a4 a5
                    a6 a7 s2 s3 s4 (wz ((file + 136) ≫ 3 + 2147450880)) (wz 2147450880) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz 0x9a4ac) fc None m0 (seg_rom bsegs)
       /\ VIA sp tp (vsv ra s0 s1 s2 s3 s4 s5 s6 s7) c s m lo file g Σ Σ g s m0 j0)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x9a45c m).
Proof using AF Hzri Hzrd Hlaws Halign.
  intros g file ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
         lo Σ Herr Hmode Hsrc Hfresh Hmsgok Houtok (Henv & Htp & Hlive & Hcl & Hcf & Hbd) Hf Hlo Hsp HART Hcall Hceil.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  cbn in Hfile.
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hrel) as Krel. clear Hrel.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 72%nat Hst.
  rename FR into FRs.
  apply (rw_cells_split_CB bsegs _ _ [] 72 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRs; [| reflexivity].
  cbn [mk_CB_cells app] in FRs.
  carve_frame 8%nat Hst.
  rename FR into FRt.
  (* add sp,sp,-80; the 9 saves *)
  do 10 zstep.
  unfold keep in Kf, Krel, Kenv, KART.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -80) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP in *; lia. }
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite Hfile; inversion Hlive; assumption).
  assert (Hb136 : 0 <= (file + 136) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte m0 _ _ (file + 136) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 136) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136. clear SH136.
  pose proof (keep_intro _ HART0) as KART0. clear HART0.
  pose proof (keep_intro _ KART) as KART'. clear KART.
  (* and a1,a0,7; bnez a1 (UBSan: the handle alignment, the trap arm closed by UTrap) *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal16. rewrite <- Hfile in Hal16.
  zstep. zstep. ubr Kal.
  (* auipc a1; ld a1,..(a1); ld s6,0(a1); add s0,a0,136; srl s5,s0,3; add s5,s5,s6 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 136) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  (* lbu a1,0(s5); bnez a1 *)
  zstep. zstep.
  first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  (* the world at sp - 80 *)
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned (Some g)) sp (wz (bv_unsigned sp + -80)) tp lo Kenv ltac:(rewrite Esp; lia) MUo
                WM ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr1].
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf Hsrc Hk1)
    as Hf1.
  destruct Hf1 as [[_ Hrel1] _].
  unfold keep in KART0, KART'.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
  split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun x H => I))|].
  split; [exact FRt|]. split; [exact FRs|].
  split; [exact Hfile|]. split; [exact Hmode|].
  split; [exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|]. split; [exact Houtok|].
  split; [exact KART0|]. split; [assumption|]. split; [exact Hst|].
  split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity| exact Hceil]|].
  split; [lia|]. split; [exact (live_keep_refl _ _ _)|].
  refine (errno_munch m m0 _ Herr MU WM _).
  pose proof (af_sp0_range RT AF Σ m KART') as Hr.
  cbn [disjoint_from]. unfold TP_A, SEGTOP_A, USTACK_TOP, STACK_WIN in *. split; [lia| exact I].
Qed.

(** The test, from 0x9a4ec: next_in NULL (nothing pending: on to 0 at 0x9a5d4); else avail_in, in and size behind
    their checks, the two UBSan pointer checks (next_in + avail_in, in + size: neither wraps), and the model's first
    test: 0 at 0x9a5d4 when the input fits the first half of [in] ([Kfit]), else gz_comp(state, Z_NO_FLUSH)'s entry
    ([Kover]). *)
Lemma vac_chk : forall (gh : G) (file : Z) (Σc : rts RT) (mm : mem) (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s1 x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  gz_relA mm file gh -> gz_ok gh -> g_mode gh = GZ_WRITE -> g_size gh <> 0 -> s_ain (g_strm gh) < 2 ^ 31 ->
  (exists off, s_src (g_strm gh) = SrcIn off) -> ART RT Σc mm -> In (file, GZ_STATE_SIZE) (rt_live RT Σc) ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> mem_inv bsegs mm ->
  (in_off gh + s_ain (g_strm gh) <= g_size gh ->
     forall y0 y1 b0 b1 b2 b3 b4 b5 y2 y3 y4 y5 y6 y7 : word,
     evt bsegs P (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 y0 y1 b0 b1 b2 b3 b4 b5 a6 a7 y2 y3 y4 y5 y6
                          y7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x9a594) fc None mm (seg_rom bsegs))) ->
  (g_size gh < in_off gh + s_ain (g_strm gh) ->
     forall b2 b3 b4 b5 : word,
     evt bsegs P (entry_st (wz 0x9a52c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (file + 136)) (wz (file + 144))
                    (wz file) (wz 0) b2 b3 b4 b5 a6 a7 (wz (file + 40)) (wz (file + 48))
                    (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 136) ≫ 3 + 2147450880))
                    (wz ((file + 40) ≫ 3 + 2147450880)) (wz ((file + 48) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6
                    F fc 0x9a984 mm)) ->
  evt bsegs P (MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (file + 136)) s1 (wz file) x1 a2 a3 a4 a5 a6
                       a7 s2 s3 s4 (wz ((file + 136) ≫ 3 + 2147450880)) (wz 2147450880) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (wz 0x9a4ac) fc None mm (seg_rom bsegs)).
Proof using AF.
  intros gh file Σc mm P ra sp gp tp t0 t1 t2 s1 x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         Hrel Hok Hmode Hsz Hain31 [off Esrc] HART Hin Hnz Hhi Hmi Kfit Kover.
  pose proof Hok as Hok'. gz_ok_parts Hok'.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  pose proof Hfields as (F1 & _ & _ & _ & _ & _ & _ & _ & F9).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Hmode; reflexivity).
  assert (Hinr : 0 < inp /\ inp + 2 * g_size gh < 2 ^ 63).
  { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in R.
    cbn [map] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
    rewrite <- Einp, Hdl in R. lia. }
  destruct (F9 Hmode) as [Fw _]. specialize (Fw Hsz). rewrite Esrc in Fw.
  assert (Eoff : in_off gh = off) by (unfold in_off; rewrite Esrc; reflexivity).
  clear Hfields Hmem Hz Hdisj Hrng F1 F9.
  (* the shadow bytes of avail_in, in and size *)
  assert (Hb40 : 0 <= (file + 40) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb48 : 0 <= (file + 48) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb144 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 40) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH40.
  pose proof (acc_zero_byte mm _ _ (file + 48) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH144.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH40 ltac:(cbn; lia)) as RD40.
  rewrite Z.add_0_r in RD40. cbn [firstn skipn] in RD40.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH48 ltac:(cbn; lia)) as RD48.
  rewrite Z.add_0_r in RD48. cbn [firstn skipn] in RD48.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH144 ltac:(cbn; lia)) as RD144.
  rewrite Z.add_0_r in RD144. cbn [firstn skipn] in RD144.
  clear SH40 SH48 SH144.
  pose proof (keep_intro _ HART) as KART. clear HART.
  (* ld a1,0(s0): next_in *)
  zstep.
  destruct Fw as [(Eni & Hoff) | (Eni & Eoff0 & Eain0)].
  2: { (* NULL (nothing pending): beqz taken, 0 *)
       subst ni. zstep. first [if_lit | br Kn].
       apply Kfit. rewrite Eoff, Eoff0, Eain0. lia. }
  subst ni.
  (* beqz a1: not taken (next_in = in + off > 0) *)
  zstep. br Kn.
  (* add s1,a0,144; srl s4,s1,3; add s4,s4,s6 *)
  zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 144) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  (* lb a2,0(s4); bnez a2: avail_in's check *)
  zstep. try rewrite vac_sxb0. zstep.
  first [if_lit | br K1 | (rewrite bv_eqb_refl; cbn [negb])].
  (* lwu a2,0(s1): avail_in *)
  zstep. try rewrite vac_zx32 by lia.
  (* not a3,a1; bltu a3,a2: next_in + avail_in does not wrap (UBSan) *)
  zstep. try rewrite zb_lxor_ones by lia. zstep.
  ubr K2.
  (* add s3,a0,48; srl s7,s3,3; add s7,s7,s6; lbu a3,0(s7); bnez a3: in's check *)
  zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 48) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep. first [if_lit | br K3].
  (* add s2,a0,40; srl a3,s2,3; add s6,a3,s6; lb a4,0(s6); ld a3,48(a0); bnez a4: size's check, in *)
  zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 40) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. try rewrite vac_sxb0. zstep. zstep.
  first [if_lit | br K4 | (rewrite bv_eqb_refl; cbn [negb])].
  (* lwu a4,0(s2); add a4,a4,a3; bltu a4,a3: in + size does not wrap (UBSan) *)
  zstep. try rewrite vac_zx32 by lia. zstep. zstep.
  ubr K5.
  (* snez a3,a3; seqz a5,a4; xor a3,a3,a5; beqz a3: in non-null against in + size zero (UBSan) *)
  zstep. zstep. zstep. zstep.
  ubr K6.
  (* add a1,a1,a2; bgeu a4,a1: the model's first test *)
  zstep. zstep.
  brf Kt.
  - apply Kfit. rewrite Eoff. lia.
  - (* li a1,0; jal gz_comp *)
    zstep. zstep.
    apply Kover. rewrite Eoff. lia.
Qed.

(** After gz_comp (return at 0x9a56c, the handle [gh] its result, no input left): avail_in's and in's checks, avail_in
    reloaded (0), in loaded, the branch to 0x9a5c8, next_in's check, next_in = in, then the epilogue (0). *)
Lemma vac_after : forall (g gh : G) (file : Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm : mem) (lo : Z)
    (j0 : list byte) (u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo ->
  VIA sp tp (vsv ra s0 s1 s2 s3 s4 s5 s6 s7) c s m lo file g Σ0 Σc gh st mm j0 ->
  frm0 fc -> g_size gh <> 0 -> s_ain (g_strm gh) = 0 -> w_back g gh -> gz_used gh = gz_used g ->
  g_size gh = g_size g -> x_pos (g_x gh) = x_pos (g_x g) -> g_direct gh = g_direct g ->
  lo + 80 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  file + GZ_STATE_SIZE <= lo ->
  evt bsegs (vac_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file
               (set_src (SrcIn 0) gh, false) st)
    (MS (mkR (wz 0x9a52c) (wz (bv_unsigned sp + -80)) gp tp u0 u1 u2 (wz (file + 136)) (wz (file + 144)) b0 b1 b2 b3
             b4 b5 b6 b7 (wz (file + 40)) (wz (file + 48)) (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 136) ≫ 3 + 2147450880)) (wz ((file + 40) ≫ 3 + 2147450880))
             (wz ((file + 48) ≫ 3 + 2147450880)) s8 s9 s10 s11 u3 u4 u5 u6)
        F (wz 0x9a52c) fc None mm (seg_rom bsegs)).
Proof using AF Hzri Hzrd Hlaws.
  intros g gh file Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm lo j0 u0 u1 u2 b0 b1 b2 b3 b4
         b5 b6 b7 u3 u4 u5 u6 F fc Henv0 HV Hfc Hsz Hain0 Hwb Eu Esz Ep Edir Hlo Hsp63 Hnz Hhi Hsep.
  pose proof HV as ((Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & FRt & FRs & Efile & Emode' & Hrel' & Hok'
                    & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hlvc & Hlkc & Herrno).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)).
  { rewrite Efile. inversion Hlive; assumption. }
  assert (Hb48 : 0 <= (file + 48) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb136 : 0 <= (file + 136) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb144 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 48) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48.
  pose proof (acc_zero_byte mm _ _ (file + 136) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 136) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH144.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH48 ltac:(cbn; lia)) as RD48.
  rewrite Z.add_0_r in RD48. cbn [firstn skipn] in RD48.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH144 ltac:(cbn; lia)) as RD144.
  rewrite Z.add_0_r in RD144. cbn [firstn skipn] in RD144.
  clear SH48 SH136 SH144.
  pose proof Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
  assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
  { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  pose proof Hmem as Hm. destruct Hm as (Hinb & _). specialize (Hinb Hsz).
  pose proof (keep_intro _ Hinb) as KHin. clear Hinb.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ Hfr') as Kfr. clear Hfr'.
  pose proof (keep_intro _ Hfields) as Kfields. clear Hfields.
  pose proof (keep_intro _ Hmem) as Kmem. clear Hmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hz.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ Herrno) as Kerr. clear Herrno.
  pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl bsegs mm) as WMs.
  assert (Hsep' : file + 248 <= bv_unsigned sp + -80) by (unfold GZ_STATE_SIZE in Hsep; lia).
  (* lb a0,0(s4); bnez a0: avail_in's check *)
  zstep. try rewrite vac_sxb0. zstep.
  first [if_lit | br K1 | (rewrite bv_eqb_refl; cbn [negb])].
  (* lbu a0,0(s7); bnez a0: in's check *)
  zstep. zstep. first [if_lit | br K2].
  (* lwu a2,0(s1): avail_in, 0 (gz_comp's post) *)
  zstep. rewrite Hain0. try rewrite vac_zx32 by lia.
  (* ld a0,0(s3): in *)
  zstep.
  (* beqz a2: taken *)
  zstep. first [if_lit | br K3].
  (* lbu a1,0(s5); bnez a1: next_in's check *)
  zstep. zstep. first [if_lit | br K4].
  (* sd a0,0(s0): next_in = in *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  unfold keep in KART, KHin, Kenv, Kfr, Kz, Krel, Kfields, Kmem, Kenv0, Kerr.
  set (g2 := set_src (SrcIn 0) gh).
  assert (Hin2 : u8arr bsegs m2 inp (gz_bytes (b_data (g_in gh)))).
  { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
    split; [| exact I]. unfold zlen in Hdl. lia. }
  assert (Hrel2 : gz_relA m2 file g2).
  { rewrite Efile.
    eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m2 gh g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - exact Hsz.
    - exact Kfields.
    - exact Kmem.
    - rewrite <- Efile. exact Kz.
    - exact Hdisj.
    - exact Hrng.
    - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
      eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      rewrite <- Efile in Hx. split; [lia| exact I].
    - rewrite <- Efile. exact Hhead.
    - rewrite <- Efile. exact Hzs.
    - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
      { intros _. cbn. lia. }
      { intros _. split; [intros _; cbn; left; split; [lia| split; [lia| rewrite Hdl; lia]]
                         | intros E; exfalso; exact (Hsz E)]. }
    - exact Hin2.
    - intros Ha. exfalso. apply Ha. exact Hain0.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  pose proof (art_live_store RT AF Σc mm m2 file GZ_STATE_SIZE file (file + 184) KART Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART2.
  assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gh))))
    by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
  destruct (Lown c st mm m2 _ (wz (bv_unsigned sp + -80)) tp lo Kenv) as [Henv2 Hf2].
  { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
    pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
  { exact WMs. }
  { assumption. }
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  assert (Herr2 : errno_cellA m2).
  { refine (errno_munch mm m2 _ Kerr MUs WMs _).
    cbn [disjoint_from]. split; [| exact I].
    pose proof (vac_errno_far Σc mm file GZ_STATE_SIZE KART Hin) as Hfar. unfold GZ_STATE_SIZE in *. lia. }
  eapply (vac_exit g g2 file Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m2 lo j0).
  - exact Kenv0.
  - split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf2 ltac:(rewrite Esp; lia) (fun x H => I)))|].
    split; [exact FRt|]. split; [exact FRs|].
    split; [exact Efile|]. split; [exact Emode'|].
    split; [exact Hrel2|]. split; [exact Hok'|]. split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|].
    split; [exact HART2|]. split; [assumption|]. split; [exact Hstk|].
    split; [exact Efr|]. split; [exact Esp0|]. split; [exact VC|].
    split; [exact Hlvc|]. split; [exact Hlkc| exact Herr2].
  - exact Hfc.
  - pose proof Hwb as (Em & Efd & _ & _ & Ewant).
    split; [split; [exact Em| split; [exact Efd| split; [| split; [intros _; exists 0; reflexivity| exact Ewant]]]]|].
    { intros _ _. split.
      - intros Ha. exfalso. apply Ha. exact Hain0.
      - intros _ Ha. exfalso. apply Ha. exact Hain0. }
    split; [exact Eu|]. split; [exact Esz|]. split; [exact Ep|]. split; [exact Edir|].
    split; [exists 0; reflexivity|].
    assert (E1 : in_off g2 = 0) by reflexivity.
    assert (E2 : s_ain (g_strm g2) = s_ain (g_strm gh)) by reflexivity.
    assert (E3 : g_size g2 = g_size gh) by reflexivity.
    split; [rewrite E1, E2, E3, Hain0; lia|].
    right. split; [rewrite E2; exact Hain0| reflexivity].
  - exact Hlo.
  - exact Hsp63.
  - exact Hnz.
  - exact Hhi.
Qed.

(** With no call, gz_vacate's credit covers its refund ([cr_compN] is the potential plus [K] unless input is
    pending). *)
Lemma vac_back_le : forall g : G, backN g <= compN g.
Proof using HKC.
  intros g. unfold cr_compN, cr_backN.
  assert (Hi : 0 <= 1 - gz_ind g) by (unfold gz_ind; destruct (s_ain (g_strm g) =? 0); lia).
  assert (0 <= KC * (1 - gz_ind g)) by (apply Z.mul_nonneg_nonneg; lia). lia.
Qed.

(** gz_vacate on gzio's both image. *)
Theorem gz_vacate_okA : gz_vacate_stmtA gops gfuel stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                          env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.
Proof using Hcomp HKC Hnobs AF Hzri Hzrd Hlaws Halign client Hstk_rt Hpcc pc_of gbind_mbind gret_mret.
  unfold gz_vacate_stmtA, call_contract_Ar.
  intros g file Hmode Hfresh Hmsgok Houtok Hain31 Hsz [off0 Esrc0]
         ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hwr & Herr) HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hat as [Hf Ha0]. subst a0.
  unfold ZB_GZ_VACATE in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  unfold ZB_GZ_VACATE_FRAME in Hlo.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof Hstk_rt as Hstk_rt'. unfold RT_STACK in Hstk_rt', Hrt.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. cbn in Hfile.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite Hfile; inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART Hin) as (_ & Hfb & _).
  assert (Hsep : file + GZ_STATE_SIZE <= lo) by lia.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by lia.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
  assert (Hsrc : src_ok g) by (intros _; exists off0; exact Esrc0).
  change (implMA bsegs node nstep obsF (gz_vacate gops gfuel g) s
            (vac_Q Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g file) cf).
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-.
    exact (vac_pro g file ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m c s lo Σ Herr Hmode Hsrc Hfresh Hmsgok Houtok Henv Hf Hlo80 Hsp HART Hcall Hceil). }
  intros ms' c' (m0 & j0 & x1 & -> & HV0) HA0.
  pose proof HV0 as (HenvA0 & Hfr0 & FRt0 & FRs0 & _ & _ & Hrel0 & _ & _ & _ & _ & HART0 & Hmi0 & Hstk0 & _ & _ & _
                     & _ & _ & Herr0).
  unfold gz_vacate.
  destruct (in_off g + s_ain (g_strm g) <=? g_size g) eqn:Efit.
  - (* the input fits the first half: 0 *)
    apply Z.leb_le in Efit. rewrite gret_mret.
    eapply (vac_ret g g file Σ Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s m lo PMc (cfg_model cf) _ c'
              eq_refl eq_refl eq_refl (Nat.le_refl _) (live_keep_refl _ _ _)).
    + pose proof (vac_back_le g). lia.
    + exact Hms.
    + exact HA0.
    + intros ms <-.
      apply (vac_chk g file Σ m0 _ ra sp gp tp t0 t1 t2 s1 x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
               fc Hrel0 Hgok Hmode Hsz Hain31 (ex_intro _ off0 Esrc0) HART0 Hin Hnz Hhi Hmi0).
      * intros _ y0 y1 b0 b1 b2 b3 b4 b5 y2 y3 y4 y5 y6 y7.
        apply (vac_exit g g file Σ Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s m m0 lo j0 ra t0 t1 t2 y0
                 y1 b0 b1 b2 b3 b4 b5 a6 a7 y2 y3 y4 y5 y6 y7 t3 t4 t5 t6 F fc Henv0 HV0 Hfc); [| exact Hlo80
                 | exact Hsp63| exact Hnz| exact Hhi].
        split; [unfold w_back; split; [reflexivity| split; [reflexivity| split; [intros H1 H2; split; assumption
                                                                                | split; intros H; exact H]]]|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exists off0; exact Esrc0|]. split; [exact Efit| left; split; [reflexivity| exact Efit]].
      * intros Ho. exfalso. lia.
  - (* it reaches past the first half: gz_comp, then next_in = in *)
    apply Z.leb_gt in Efit. rewrite gbind_mbind.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
              (fun ms => exists b2 b3 b4 b5 : word,
                 ms = entry_st (wz 0x9a52c) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (file + 136))
                        (wz (file + 144)) (wz file) (wz 0) b2 b3 b4 b5 a6 a7 (wz (file + 40)) (wz (file + 48))
                        (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 136) ≫ 3 + 2147450880))
                        (wz ((file + 40) ≫ 3 + 2147450880)) (wz ((file + 48) ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4
                        t5 t6 F fc 0x9a984 m0) c' Hms HA0).
    { intros ms <-.
      apply (vac_chk g file Σ m0 _ ra sp gp tp t0 t1 t2 s1 x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
               fc Hrel0 Hgok Hmode Hsz Hain31 (ex_intro _ off0 Esrc0) HART0 Hin Hnz Hhi Hmi0).
      - intros Hf'. exfalso. lia.
      - intros _ b2 b3 b4 b5. apply evt_done. exists b2, b3, b4, b5. reflexivity. }
    intros ms2 c2 (b2 & b3 & b4 & b5 & ->) HA2.
    pose proof (Hcomp g file Z_NO_FLUSH 0) as HCo. rewrite Hpcc in HCo.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HCo; [unfold Z_BLOCK, Z_NO_FLUSH; lia | exact Hmode | exact Hfresh | exact Hmsgok | exact Houtok | lia
                 | exact Hsz].
    + exact HenvA0.
    + split.
      { split; [split; [split; [exact Hfile| exact Hrel0]|]| reflexivity].
        intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hgok| split; [lia| exact Hhi]]. }
      split; [rewrite gzw_wz; reflexivity|].
      split; [exact Hwr|].
      split.
      * intros bs off ua Esrs. rewrite Esrc0 in Esrs. discriminate Esrs.
      * split; [| exact Herr0].
        intros bs off Esrs. rewrite Esrc0 in Esrs. discriminate Esrs.
    + cbv beta. rewrite Esrc0. constructor.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART0.
    + split; [rewrite Esp; exact Hstk0|]. split; [exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
      rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp. lia.
    + exact Hfk.
    + exact Hcr.
    + exact Hlvr.
    + exact HA2.
    + intros [g3 r] st1 cf3 (Σ3 & HA3 & Hfr3' & Hcr3' & Hsp03' & Hvsh3' & Hlv3' & Hlk3').
      cbv beta in Hcr3', Hlk3'. cbn [fst] in Hcr3', Hlk3'.
      destruct (asta_eq RT Σ3 _ _ cf3 HA3) as (ms3 & (Hpost & Haft) & HA3e).
      destruct Hpost as (u0 & u1 & u2 & b0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F3 & fc3 & m1 &
                         -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      destruct Haft as (HART3 & Hmi3 & Hstk3). rewrite Esp in Hstk3. cbn [ms_mem fst snd] in *.
      destruct HR3 as (((Ea0 & Hgzf3) & Hfresh3 & Hmsg3 & Hout3) & Hwb & Eu3 & Hr & Esz & Ep3 & Hain3 & Edir3 & Hnf3
                       & Hain0 & Herr3).
      subst b0.
      pose proof Hgzf3 as [[Hfile3 Hrel3] Hok3]. destruct (Hok3 g3 eq_refl) as [Hgok3 _].
      pose proof Hwb as (Emd3 & Efd3 & _ & _ & _).
      specialize (Esz Hsz).
      cbv beta iota. rewrite Hain0. change (0 =? 0) with true. cbv iota. rewrite gret_mret.
      assert (HV3 : VIA sp tp (vsv ra s0 s1 s2 s3 s4 s5 s6 s7) c s m lo file g Σ Σ3 g3 st1 m1 j0).
      { split; [exact Henv3|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr0 (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr3
                                                        ltac:(rewrite Esp; lia) (fun x H => H)))|].
        split; [apply (rw_cells_agree bsegs m0 m1 _ _ FRt0); intros x Hx; eapply Labove;
                [exact Hfr3| rewrite Esp; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia
                | eapply (vac_errno_above Σ m0 _ HART0); lia]|].
        split; [apply (rw_cells_agree bsegs m0 m1 _ _ FRs0); intros x Hx; eapply Labove;
                [exact Hfr3| rewrite Esp; try unfold vsv in Hx; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia
                | eapply (vac_errno_above Σ m0 _ HART0); lia]|].
        split; [exact Hfile3|]. split; [rewrite Emd3; exact Hmode|].
        split; [exact Hrel3|]. split; [exact Hgok3|]. split; [exact Hfresh3|]. split; [exact Hmsg3|].
        split; [exact Hout3|].
        split; [exact HART3|]. split; [exact Hmi3|]. split; [exact Hstk3|].
        split; [exact Hfr3'|]. split; [exact Hsp03'|]. split; [split; [exact Hvsh3'| exact Hceil]|].
        split; [lia|]. split; [exact Hlk3'| exact Herr3]. }
      eapply (vac_ret g (set_src (SrcIn 0) g3) file Σ Σ3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m
                lo (fun _ => True) (cfg_model cf3) _ cf3 Hfr3' Hsp03' Hvsh3' ltac:(lia) Hlk3' Hcr3' mat_stable_true
                (asta_pin RT Σ3 _ _ cf3 HA3e)).
      intros ms <-.
      replace (ret_pc (wz 0x9a52c)) with (wz 0x9a52c) by (apply bv_eq; vm_compute; reflexivity).
      exact (vac_after g g3 file Σ Σ3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo j0 u0 u1 u2
               (gzw r) w1 w2 w3 w4 w5 w6 w7 u3 u4 u5 u6 F3 fc3 Henv0 HV3 Hfc3 ltac:(rewrite Esz; exact Hsz) Hain0
               Hwb Eu3 Esz Ep3 Edir3 Hlo80 Hsp63 Hnz Hhi Hsep).
Qed.

End Gzvacate.
