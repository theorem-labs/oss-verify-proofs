(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzWalkAS GzCloseContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Notation wz := (Z_to_bv 64).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

Section Gzclose.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzclose = 0x98788.
Hypothesis Hpcr : pc_of FGzclose_r = 0x8cfd4.
Hypothesis Hpcw : pc_of FGzclose_w = 0x9b4ac.
(** gzclose's frame (16 bytes) is popped before the jump: each arm runs at gzclose's sp. *)
Hypothesis Hstk16 : 16 <= stack_of FGzclose.
Hypothesis Hstk_r : stack_of FGzclose_r <= stack_of FGzclose.
Hypothesis Hstk_w : stack_of FGzclose_w <= stack_of FGzclose.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hfk_r : (fk_of FGzclose_r <= fk_of FGzclose)%nat.
Hypothesis Hfk_w : (fk_of FGzclose_w <= fk_of FGzclose)%nat.
Hypothesis Hlv_r : (lv_of FGzclose_r <= lv_of FGzclose)%nat.
Hypothesis Hlv_w : (lv_of FGzclose_w <= lv_of FGzclose)%nat.
Variables (rd_eof wr_ok : St -> Z -> Prop).
(** The write side's credit terms (GzAW.GzCreditA). *)
Variables (Cc Kc : Z) (phi : DS -> Z) (PHI0 : Z).
(** The two arms' statements. *)
Hypothesis HR : gzclose_r_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                  cl_live cl_frames RT nstep fk_of cr_of lv_of rd_eof.
Hypothesis HW : gzclose_w_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                  frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of Cc Kc phi PHI0.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation atf := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzclose's result relation and post at runtime state [Σ']. *)
Definition gcl_R (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m'.

Definition gcl_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) (gcl_R file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** A callee's post, from its entry memory [m1] (gzclose's frame store since [m]), as gzclose's. *)
Lemma gcl_post_of : forall (Xc : list (Z * Z)) (Rc : option G * Z -> St -> mem -> word -> Prop) (file : Z)
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s' : St) (m m1 : mem)
    (lo : Z) (r : option G * Z) (ms' : machine_state),
  frame c s s m m1 sp [] -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall m2 a0, frame c s s' m1 m2 sp Xc -> Rc r s' m2 a0 -> gcl_R file r s' m2 a0) ->
  gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    c s m1 lo Xc [] (fun r => owned (fst r)) Rc r s' ms' ->
  rt_after_f RT Σ' (bv_unsigned sp) lo m1 (ms_mem ms') ->
  gcl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r s' ms'.
Proof.
  intros Xc Rc file Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 lo r ms' Hf1 HXc HRc
         (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & Hfc2 & Henv2
          & Hfr2 & Hkp2 & HR2) Haft.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _).
  split; [| exact Haft].
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2, m2.
  split; [reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hf1 (Z.le_refl _) (fun _ _ => I))
                   (Lmono _ _ _ _ _ sp sp Xc ERRNO_IV Hfr2 (Z.le_refl _) HXc))|].
  split; [apply keeps_nil| exact (HRc m2 b0 Hfr2 HR2)].
Qed.

(** NULL: Z_STREAM_ERROR, the frame pushed and popped. *)
Lemma gclA_null : forall (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned None) sp tp lo ->
  atf None file s m a0 -> errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gcl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x98788 m).
Proof.
  intros file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hec Hlo Hfc HART Hcall.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
  unfold entry_st. rewrite ?gzw_wz.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kenv, KART, Kec.
  assert (Hec0 : errno_cellA mf).
  { apply (errno_munch m mf _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -16) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned None)) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  destruct (Lown c s m mf (owned None) sp tp lo Kenv MUo WM ltac:(assumption)) as [Henv1 Hfr1].
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 16) with 16 in Hsfr. replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART0) as KART0. clear HART0.
  pose proof (keep_intro _ Hec0) as Kec0. clear Hec0.
  pose proof (keep_intro _ Hst) as Kstk. clear Hst.
  (* beqz a0: NULL; li a0,-2; ld ra; add sp,16; ret *)
  zstep. if_lit.
  zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, Kenv1, KART0, Kec0, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [exact Kenv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
    split; [apply keeps_nil|].
    split; [split; [cbn [snd]; unfold Z_STREAM_ERROR; rewrite gzw_wz;
                    first [reflexivity | apply bv_eq; vm_compute; reflexivity]| exact I]|].
    split; [unfold Z_STREAM_ERROR; cbn; lia| split; [reflexivity| exact Kec0]].
  - split; [exact KART0|]. split; [assumption|].
    apply (stk_merge bsegs mf lo (bv_unsigned sp + -16) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** At an arm's entry (the frame popped, the jump done): gzclose's registers, the handle in a0, memory [m1] after the
    frame's store. *)
Definition gcl_atJ (g : G) (pcj : Z) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (a1 a2 a3 : word),
    ms = entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc pcj m1
    /\ env c s m1 (owned (Some g)) sp tp lo /\ frame c s s m m1 sp [] /\ mem_inv bsegs m1 /\ ART RT Σ m1
    /\ stk bsegs m1 lo (bv_unsigned sp) /\ keeps bsegs (fp_of addr (owned (Some g))) m m1 /\ errno_cellA m1.

(** A handle: its mode (behind its shadow check) picks the arm. *)
Lemma gclA_jump : forall (g : G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  atf (Some g) file s m a0 -> errno_cellA m -> api_ok (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzclose -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gcl_atJ g (if g_mode g =? GZ_READ then 0x8cfd4 else 0x9b4ac) s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x98788 m).
Proof.
  intros g file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hec Hapi Hlo HART Hcall.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file a0. gz_ok_parts Hgok.
  unfold entry_st. rewrite ?gzw_wz.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (Hec0 : errno_cellA mf).
  { apply (errno_munch m mf _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -16) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  destruct (Lown c s m mf (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [Henv1 Hfr1].
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 16) with 16 in Hsfr. replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  assert (Hstk1 : stk bsegs mf lo (bv_unsigned sp))
    by (apply (stk_merge bsegs mf lo (bv_unsigned sp + -16) (bv_unsigned sp)); [exact Hst| exact Hsfr| lia]).
  (* the head after the frame's store (which misses the state block) *)
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf _ g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  rd Hacc mf (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ Hfr1) as Kfr1. clear Hfr1.
  pose proof (keep_intro _ HART0) as KART0. clear HART0.
  pose proof (keep_intro _ Hstk1) as Kstk1. clear Hstk1.
  pose proof (keep_intro _ Hk0) as Kk0. clear Hk0.
  pose proof (keep_intro _ Hec0) as Kec0. clear Hec0.
  (* beqz a0: a handle *)
  zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  (* each arm: ld ra; add sp,16; j *)
  all: zstep; zstep; zstep.
  all: unfold keep in Kenv1, Kfr1, KART0, Kstk1, Kk0, Kec0.
  - (* not reading: gzclose_w *)
    assert (Eb : (g_mode g =? GZ_READ) = false)
      by (apply Z.eqb_neq; unfold GZ_READ; intros E; apply K2; rewrite E; reflexivity).
    rewrite Eb. apply evt_done. unfold gcl_atJ, entry_st. do 4 eexists. split; [reflexivity|].
    split; [exact Kenv1|]. split; [exact Kfr1|]. split; [assumption|]. split; [exact KART0|].
    split; [exact Kstk1|]. split; [exact Kk0| exact Kec0].
  - (* reading: gzclose_r *)
    assert (Hm : g_mode g = 7247) by (first [lia | apply mod64_int_eq_l in K2; [lia|lia|lia]]).
    assert (Eb : (g_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact Hm).
    rewrite Eb. apply evt_done. unfold gcl_atJ, entry_st. do 4 eexists. split; [reflexivity|].
    split; [exact Kenv1|]. split; [exact Kfr1|]. split; [assumption|]. split; [exact KART0|].
    split; [exact Kstk1|]. split; [exact Kk0| exact Kec0].
Qed.

Theorem gzclose_okA : gzclose_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                        env frame cl_live cl_frames rd_eof wr_ok RT nstep fk_of cr_of lv_of Cc Kc phi PHI0.
Proof.
  unfold gzclose_stmtAr, call_contract_Ar. intros f file Hroom Hmod Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hrok & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & Hsp16).
  destruct f as [g|].
  2: { (* NULL *)
    change (gzclose gops gfuel None) with (gret gops (@None G, Z_STREAM_ERROR)). rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (gcl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s) cf
             Hms HAp).
    - intros ms <-. exact (gclA_null file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
      split; [reflexivity|]. split; [cbn [fst cr_backo cr_close]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. exact (live_keep_refl _ _ _). }
  (* a handle: to the arm's entry *)
  change (cr_close cr_of Cc Kc phi PHI0 (Some g))
    with (if g_mode g =? GZ_READ then cr_of FGzclose_r
          else cr_flusho Cc Kc phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error) in Hcr |- *.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof (Hmod g eq_refl) as Hmd.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (gcl_atJ g (if g_mode g =? GZ_READ then 0x8cfd4 else 0x9b4ac) s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6
              a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc) cf Hms HAp).
  { intros ms <-. exact (gclA_jump g file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                           s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hapi Hlo HART Hcall). }
  intros ms1 c1 (m1 & a1' & a2' & a3' & -> & Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hk1 & Hec1) HA1.
  pose proof Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file a0.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
                (proj1 (Hapi g eq_refl)) Hk1) as Hf1.
  assert (HenvA1 : env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g)) sp tp lo)
    by exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (Hcall1 : call_ok RT Σ m1 sp lo).
  { unfold call_ok. split; [exact Hstk1|]. split; [exact Hsp0|]. split; [exact Hrt|]. split; [exact Htop| exact Hsp16]. }
  assert (Ea0 : wz (addr (g_self g)) = wz (addr (g_self g))) by reflexivity.
  unfold gzclose. destruct (g_mode g =? GZ_READ) eqn:Eb; try rewrite Eb in HA1; try rewrite Eb in Hcr.
  - (* reading: gzclose_r *)
    assert (HA1r : ASTA RT Σ (WalkB.pin PMc (cfg_model cf))
                     (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5
                            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (pc_of FGzclose_r) m1)) c1)
      by (rewrite Hpcr; exact HA1).
    eapply implMA_mono.
    { exact (HR (Some g) (addr (g_self g)) Hapi ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3' a4 a5 a6
               a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 c s lo Σ (WalkB.pin PMc (cfg_model cf)) c1 HenvA1
               (conj (conj Hf1 Ea0) (conj Hrok Hec1)) (Forall_nil _) ltac:(lia) Hsp Hfc
               (pin_fdfs_only PMc (cfg_model cf) Hfd) (pin_mat_stable PMc (cfg_model cf) Hms) HART1 Hcall1 Hceil
               ltac:(lia) ltac:(lia) ltac:(lia) HA1r). }
    intros r s' c' (Σ' & HA' & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
    (* the handle is gone (gzclose_r's R), so the refund is 0 *)
    assert (Enr : fst r = None).
    { destruct (ASTA_unpack RT Σ' _ _ c' HA') as (ms0 & [Hpost0 _] & _).
      destruct Hpost0 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & _ &
                          _ & _ & _ & _ & (_ & _ & _ & Hnone & _)).
      exact (Hnone g eq_refl ltac:(apply Z.eqb_eq; exact Eb)). }
    exists Σ'.
    split; [| split; [exact Hfr'| split; [rewrite Enr; cbn [cr_backo]; lia| split; [exact Hsp0'| split; [exact Hvs'|
             split; [lia| exact Hlk']]]]]].
    eapply asta_mono; [exact HA'|]. intros ms' [Hpost Haft].
    eapply (gcl_post_of ERRNO_IV _ (addr (g_self g)) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 lo
              r ms' Hfr1 (fun x H => H)).
    2: exact Hpost.
    2: exact Haft.
    intros m2 a0' _ (Er0 & Hrng & _ & Hnone & Hec2).
    pose proof (Hnone g eq_refl ltac:(apply Z.eqb_eq; exact Eb)) as En.
    split; [split; [exact Er0| rewrite En; exact I]|]. split; [exact Hrng|]. split; [exact En| exact Hec2].
  - (* writing: gzclose_w *)
    assert (Hw : forall g', Some g = Some g' -> g_mode g' = GZ_WRITE).
    { intros g' E. injection E as <-. destruct Hmd as [E|E]; [| exact E].
      exfalso. rewrite E in Eb. discriminate Eb. }
    assert (HA1w : ASTA RT Σ (WalkB.pin PMc (cfg_model cf))
                     (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5
                            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (pc_of FGzclose_w) m1)) c1)
      by (rewrite Hpcw; exact HA1).
    eapply implMA_mono.
    { exact (HW (Some g) (addr (g_self g)) Hroom Hw Hapi ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3'
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 c s lo Σ (WalkB.pin PMc (cfg_model cf))
               c1 HenvA1 (conj (conj Hf1 Ea0) (conj Hwok Hec1)) (Forall_nil _) ltac:(lia) Hsp Hfc
               (pin_fdfs_only PMc (cfg_model cf) Hfd) (pin_mat_stable PMc (cfg_model cf) Hms) HART1 Hcall1 Hceil
               ltac:(lia) ltac:(lia) ltac:(lia) HA1w). }
    intros r s' c' (Σ' & HA' & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
    exists Σ'. split; [| split; [exact Hfr'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia| exact Hlk']]]]]].
    eapply asta_mono; [exact HA'|]. intros ms' [Hpost Haft].
    eapply (gcl_post_of ERRNO_IV _ (addr (g_self g)) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 lo
              r ms' Hfr1 (fun x H => H)).
    2: exact Hpost.
    2: exact Haft.
    intros m2 a0' _ (HRf & Hrng & Hnone & Hec2).
    split; [exact HRf|]. split; [exact Hrng|]. split; [exact Hnone| exact Hec2].
Qed.

End Gzclose.
