(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openB2 — gzopen_okAW, the NULL return

    gz_open's section of record (the callees, the laws, gzopen's entry), gzopen's post [goQ] (gzopen_stmtAW's,
    for the entry), and [goS_free]: from the free of the state (0x87748, a0 = the state; a rejected mode, '+', or
    after open failed and the path copy is freed) through the runtime's free ([RtCalleesB.free_specA]) and gz_open's
    epilogue to the NULL return, refining [gfree (Some p) ;;; ret None] by 0 bits. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB KitB WalkB RtCalleesB IcptSnB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMAW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsBW GzOpenBW GzLibContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import RzCPSI WPathA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzOpenB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW GzWriteCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA GzSzA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzStrlenAF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openBW2 PGz_openBW3 PGz_openBW4 PGz_openBW5 PGz_openBW6 PGz_openBW7 PGz_openBW8 PGz_openBK0 PGz_openBM PGz_openKit PGz_openB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require GzWalkAS.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma goS_site_free : In GOA_FREE_RA ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_FREE_RA. repeat (first [left; reflexivity | right]). Qed.

(** The level and strategy parse_mode leaves (plain pm_ok (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenLoop.v)'s last two conjuncts). *)
Definition goS_lvl_ok (p : gzmode) : Prop := -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4.

Lemma goS_lvl_step : forall c p p', goA_pm_step c p = Some p' -> goS_lvl_ok p -> goS_lvl_ok p'.
Proof.
  intros c p p' E [Hl Hs]. unfold goA_pm_step in E.
  destruct ((48 <=? c) && (c <=? 57)) eqn:Ed.
  { injection E as <-. apply andb_true_iff in Ed as [E1 E2]. apply Z.leb_le in E1, E2.
    unfold goS_lvl_ok. cbn. lia. }
  repeat match type of E with
         | (if ?b then _ else _) = _ => destruct b
         end; try discriminate; injection E as <-; unfold goS_lvl_ok; cbn;
    unfold Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED; lia.
Qed.

Lemma goS_lvl_parse : forall l p p', parse_mode l p = Some p' -> goS_lvl_ok p -> goS_lvl_ok p'.
Proof.
  induction l as [|c l IH]; intros p p' E H; [cbn in E; injection E as <-; exact H|].
  rewrite goA_parse_cons in E. destruct (goA_pm_step c p) as [p1|] eqn:E1; [| discriminate].
  exact (IH p1 p' E (goS_lvl_step c p p1 E1 H)).
Qed.

Lemma goS_lvl_mode0 : goS_lvl_ok mode0.
Proof. unfold goS_lvl_ok, mode0. cbn. unfold Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. lia. Qed.

(** 1.4: gz_open keeps the open-flag bits in s0 (O_CLOEXEC / O_NONBLOCK), a small word below any stack address. *)
Lemma goS_flags_rng : forall p, 0 <= goA_flags p < 2 ^ 20.
Proof. intros p. unfold goA_flags. destruct (pm_cloexec p), (pm_nonblock p); vm_compute; split; congruence. Qed.

Lemma goS_site_m2 : In GOA_RM2 ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_RM2. repeat (first [left; reflexivity | right]). Qed.

(** The word form gives implMA at the same node relation: every
    word's continuation can be the same trace set, and a word-following path is a path. *)
Lemma goS_t_alt_const : forall {I : Type} (i0 : I) (T : TSet), t_eq (t_alt (fun _ : I => T)) T.
Proof. intros I i0 T tr. split; [intros (_ & H); exact H| intros H; exists i0; exact H]. Qed.

Lemma goS_implMA_of_implMAW : forall (nstep : node -> Model -> resp -> Model -> list event -> Prop) {St A}
    (act : @Mg node St A) (s : St) (Q : A -> St -> config -> Prop) (c : config),
  ImplMAW.implMAW bsegs nstep obsF act s Q c -> implMA bsegs node nstep obsF act s Q c.
Proof.
  intros nstep St A act s Q c H Hpre T c0 E Hk. subst c0.
  apply (rz_conseq' bsegs c (t_alt (fun _ : list bool => T))); [| exact (goS_t_alt_const [] T)].
  apply (H Hpre (fun _ => T) c eq_refl).
  intros w c' (a & s' & mo1 & w' & Hp & Ho & Hq). apply Hk.
  exists a, s', mo1. split; [exact (wpathA_tpath nstep _ _ _ _ _ _ _ Hp)| split; [exact Ho| exact Hq]].
Qed.

Section GoS.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Variables (pc_of stack_of : gz_fn -> Z) (cpc_of cstack_of : gz_callee -> Z).
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_c : forall cf, 176 + cstack_of cf <= stack_of FGzopen.
Hypothesis Hstk_rt : 176 + RT_STACK <= stack_of FGzopen.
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
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis NB_FREE : forall p s mo, wnobits nstep (gfree gops p s) mo.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation implMAWk := (ImplMAW.implMAWk bsegs nstep obsF).

(** ** strlen(path), malloc(len + 1), snprintf, open, the lseeks *)


Hypothesis Hcpc_s : cpc_of CStrlen = 0x47384.
Hypothesis Hcpc_sn : cpc_of CSnprintf = GOA_SNP.
Hypothesis Hcpc_o : cpc_of COpen = GOA_OPEN.
Hypothesis Hcpc_l : cpc_of CLseek = GOA_LSEEK.
Hypothesis Hstrlen : strlen_cspecAF addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hsnp : snprintf1_cspecAF addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hopen : open_cspecAW gops addr env frame client cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HopenF : open_cspecA gops addr env frame client cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hlseek : lseek_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis NB_LSEEK : forall fd off wh s mo, wnobits nstep (c_lseek gops fd off wh s) mo.
Hypothesis LIT : ro_litA RT 0x21280 3.

Hypothesis Hcpc_m : cpc_of CMalloc = 0x58a70.
Hypothesis Hcr2 : 2 * mcost 1 <= cr_of FGzopen.
Hypothesis Hlv2 : (2 <= lv_of FGzopen)%nat.
Hypothesis Hmalloc : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis NB_MALLOC : forall n s mo, wnobits nstep (gmalloc gops n s) mo.
Hypothesis KEEP_MALLOC : forall n s mo tr r mo', tpath nstep (gmalloc gops n s) mo tr r mo' -> obsF mo mo'.
(** Owned blocks are 16-aligned (GzEnvLaws' law); live chunks lie off the shadow region (A/F_achk's SHADOW_LO /
    SHADOW_HI: GzA/ArtIsn's [rta_live_shadow] at RTA). *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis AOFF_ALL : forall Σ (m : mem) p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  p + n <= 0x7fff8000 \/ 0x10007fff8007 <= p.
Hypothesis Hclacc : law_client_accF frame cl_frames.
Hypothesis Hclframe : law_client_frame frame client.
Hypothesis Hcl_ssp : forall c s sp, client c s sp D_iface.SSP_GUARD 8.
Hypothesis Hclsp : law_client_sp client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.

(** gzopen's entry: the caller's world, gz_open's frame values. *)
Section Entry.
Variables (c : Cl) (s0st : St) (m0 : mem) (Σ0 : rts RT) (usp lo : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word) (P : Z).
Variables (F : bvmap 5 word) (fc : bv 32).
Hypothesis ENV0 : env_A Σ0 c s0st m0 [] (wz usp) tp lo.
Hypothesis HTP : tp = wz TP_A.
Hypothesis LOSTK : lo <= usp - stack_of FGzopen.
Hypothesis U16 : usp mod 16 = 0.
Hypothesis FC0 : frm0 fc.
Hypothesis CALL0 : call_ok RT Σ0 m0 (wz usp) lo.
Hypothesis CEIL0 : usp <= rt_ceil RT Σ0.
Hypothesis FRB0 : (length (rt_frames RT Σ0) + fk_of FGzopen <= FRAMES_MAX)%nat.
Hypothesis CRB0 : cr_of FGzopen <= rt_credit RT Σ0.
Hypothesis LVB0 : Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzopen) <= LIVE_MAX.
Hypothesis USP : 176 <= usp < 2 ^ 63.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation goI := (goI addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp).
Local Notation frA A := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).

(** gzopen_stmtAW's result relation and post (the statement's, at this entry). *)
Definition goR (r : option G) (s' : St) (m' : mem) (a0' : word) : Prop :=
  (exists file, gzf s' m' file r /\ a0' = wz file) /\ open_ok r /\ mode_ok r /\ api_ok r
  /\ (exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]) /\ sz_ok r /\ pot_fresh r.

Definition goQ (r : option G) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (env_A Σ') frame cra (wz usp) gp tp cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11
                    c s0st m0 lo ERRNO_IV [] (fun r => owned r) goR r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned (wz usp)) lo m0 (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzopen)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') [] (owned r).

Lemma goS_sp176 : bv_unsigned (wz (usp + -176)) = usp + -176.
Proof. apply unsigned_lit. lia. Qed.

Lemma goS_usp : bv_unsigned (wz usp) = usp.
Proof. apply unsigned_lit. lia. Qed.

(** errno's cell across a call that writes no client memory. *)
Lemma goS_errno_frame : forall st st' m m' sp, frame c st st' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof.
  intros st st' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c st st' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c st sp) ltac:(lia) I).
Qed.

(** gz_open's frame cells (above the callee's sp) across a call. *)
Lemma goS_fr_carry : forall st st' m1 m2 X cs, frame c st st' m1 m2 (wz (usp + -176)) X ->
  rw_cells bsegs m1 (usp + -176) cs -> (cells_size cs <= 176)%nat ->
  (forall x, usp + -176 <= x < usp -> outside X x) -> rw_cells bsegs m2 (usp + -176) cs.
Proof.
  intros st st' m1 m2 X cs Hf H Hs HX. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree bsegs m1 m2 _ cs H). intros x Hx. eapply Labove; [exact Hf| rewrite goS_sp176; lia|].
  apply HX. lia.
Qed.

(** The free of the state from free's entry, gz_open's epilogue, the NULL return. *)
Lemma goS_free_e : forall (p : ptr) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> bv_unsigned s0 < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_FREE_RA) (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (addr p)) a1 a2 a3 a4 a5
                              a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc' GOA_FREEF m1)) cf ->
  implMAWk 0 (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) st goQ cf.
Proof.
  intros p Σ st m1 j0 k8 k16 k24 k32 t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 PMc
    cf F' fc' FC' HI FR EN Hs0 Hcr Hlv Hfd Hms HA1.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (HenvI & HfrI & HmiI & HARTI & HstI & HlI & HclI & HcfI & HbdI & EfrI & EspI & EvshI & HlkI).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof (Hstk_c CFree) as HsF. pose proof (Hcstk CFree) as HcF.
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite goS_usp in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  rewrite GBIND.
  replace GOA_FREEF with (cpc_of CFree) in HA1 by (rewrite Hcpc_f; reflexivity).
  eapply (wk_callAu0 RT nstep Hnobs).
  1: exact (Hfree [] [] p GZ_STATE_SIZE).
  17: exact HA1.
  - intros mo. exact (NB_FREE (Some p) st mo).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_FREE_RA)) with GOA_FREE_RA by (vm_compute; reflexivity). exact goS_site_free.
    + left. rewrite E176. exact Hs0.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC'.
  - exact Hfd.
  - exact Hms.
  - exact HARTI.
  - split; [rewrite E176; exact HstI|]. split; [rewrite EspI; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ EvshI). lia.
  - rewrite EfrI. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros [] st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_FREE_RA) in HAe by (unfold GOA_FREE_RA; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ [] Σ Σ' st st' m1 m2 []
                  HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    rewrite GRET.
    eapply (wk_ret_evt RT AF nstep None st' goQ Σ' (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ' _ _ cf' HAe)).
    { intros ms <-. exact (goA_w7z usp (addr p) cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F2 fc2
                             j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2). }
    intros c3 HA3.
    pose proof HI2 as (Henv3 & Hfr3 & _ & _ & _ & _ & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Evsh3 & Hlk3).
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add goA_fr1] in Hsfr.
    change (Z.of_nat 176) with 176 in Hsfr. replace (usp + -176 + 176) with usp in Hsfr by lia.
    exists Σ'. split.
    { eapply (asta_mono RT); [exact (asta_true RT Σ' _ _ c3 HA3)|].
      intros ms (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      split.
      - exists t0', t1', t2', (wz 0), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F2, fc2, m2.
        split; [reflexivity|]. split; [exact Hfc2|].
        split.
        { cbn [GzContracts.owned]. split; [| split; [exact HTP| split; [constructor| split; [exact Hcl3|
                                                       split; [exact Hcf3| cbn [length] in *; lia]]]]].
          pose proof ENV0 as (Henv0 & _).
          apply (Lpop c st' m2 [] (wz usp) (wz (usp + -176)) tp lo s0st m0 [] Henv3 Henv0); rewrite E176, Eu; [lia|].
          exact Hsfr. }
        split; [exact Hfr3|]. split; [apply keeps_nil|].
        split; [exists 0; split; [split; [reflexivity| intros g E; discriminate]| reflexivity]|].
        split; [split; intros g E; discriminate|]. split; [intros g E; discriminate|].
        split; [intros g E; discriminate|].
        split; [destruct EN2 as [v Hv]; exists v; unfold D_defs.ERRNO_A; exact Hv|].
        split; [exact sz_ok_none| intros g E; discriminate].
      - cbn [ms_mem]. split; [exact HART2|]. split; [exact Hmi2|]. rewrite Eu.
        apply (stk_merge bsegs m2 lo (usp + -176) usp); [exact Hstk2| exact Hsfr| lia]. }
    split; [rewrite Efr', EfrI; reflexivity|]. split; [lia|].
    split; [rewrite Esp', EspI; reflexivity|]. split; [rewrite Evsh', EvshI; reflexivity|].
    split; [lia|]. exact Hlk3.
Qed.

(** The free of the state from its call (0x87748), gz_open's epilogue, the NULL return. *)
Lemma goS_free : forall (p : ptr) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> bv_unsigned s0 < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 s2
                             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_FREE) fc' None m1 (seg_rom bsegs))) cf ->
  implMAWk 0 (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) st goQ cf.
Proof.
  intros p Σ st m1 j0 k8 k16 k24 k32 ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    PMc
    cf F' fc' FC' HI FR EN Hs0 Hcr Hlv Hfd Hms HA.
  eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. apply goA_w7a. }
  intros c1 HA1.
  exact (goS_free_e p Σ st m1 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           (pin PMc (cfg_model cf)) c1 F' fc' FC' HI FR EN Hs0 Hcr Hlv (pin_fdfs_only PMc _ Hfd)
           (pin_mat_stable PMc _ Hms) HA1).
Qed.

Lemma goS_site_freeq : In GOA_FREE_RQ ALLOC_RAS.
Proof. unfold ALLOC_RAS, GOA_FREE_RQ. repeat (first [left; reflexivity | right]). Qed.

(** After open failed (free(q)'s entry, 0x5878c from 0x87a58): free(q), free(state), the NULL return. *)
Lemma goS_free2 : forall (p q : ptr) (n : Z) (Σ : rts RT) (st : St) (m1 : mem) (j0 k8 k16 k24 k32 : list byte)
    (t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  frm0 fc' ->
  goI [(q, n); (p, GZ_STATE_SIZE)] Σ st m1 ->
  rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m1 -> 0 < addr p < usp - 176 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_FREE_RQ) (wz (usp + -176)) gp tp t0 t1 t2 (wz (addr p)) s1 (wz (addr q)) a1 a2
                              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc' GOA_FREEF m1)) cf ->
  implMAWk 0 (gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)))
    st goQ cf.
Proof.
  intros p q n Σ st m1 j0 k8 k16 k24 k32 t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 PMc
    cf F' fc' FC' HI FR EN Hp Hcr Hlv Hfd Hms HA1.
  pose proof HI as (HenvI & HfrI & HmiI & HARTI & HstI & HlI & HclI & HcfI & HbdI & EfrI & EspI & EvshI & HlkI).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof (Hstk_c CFree) as HsF. pose proof (Hcstk CFree) as HcF.
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite goS_usp in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (EP : bv_unsigned (wz (addr p)) = addr p) by (apply unsigned_lit; lia).
  rewrite GBIND.
  replace GOA_FREEF with (cpc_of CFree) in HA1 by (rewrite Hcpc_f; reflexivity).
  eapply (wk_callAu0 RT nstep Hnobs).
  1: exact (Hfree [] [(p, GZ_STATE_SIZE)] q n).
  17: exact HA1.
  - intros mo. exact (NB_FREE (Some q) st mo).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_FREE_RQ)) with GOA_FREE_RQ by (vm_compute; reflexivity). exact goS_site_freeq.
    + left. rewrite E176, EP. lia.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC'.
  - exact Hfd.
  - exact Hms.
  - exact HARTI.
  - split; [rewrite E176; exact HstI|]. split; [rewrite EspI; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ EvshI). lia.
  - rewrite EfrI. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros [] st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_FREE_RQ) in HAe by (unfold GOA_FREE_RQ; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st' m1
                  m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ' (fun _ => True) (cfg_model cf')).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ' _ _ cf' HAe). }
    { intros ms <-. apply goA_w7q. }
    intros c3 HA3.
    refine (goS_free_e p Σ' st' m2 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 Hfc2 HI2 FR2 EN2 _ _ _ _ _ HA3);
      [rewrite EP; lia| lia| lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
      | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)].
Qed.

(** ** gz_open's head: the entry, malloc(248), the mode *)


(** The path's slack cut to its aligned word (inside [P, P + 16) for an 8-aligned path shorter than 16). *)
Definition goS_slk (m : mem) (P' : Z) (bs : list Z) : Prop :=
  exists sl : list byte, bytes_at bsegs m (P' + zlen bs + 1) sl /\ Z.of_nat (length sl) = (- (P' + zlen bs + 1)) mod 8.

Lemma goS_slk_of : forall m P' bs, str_slackA m P' bs -> goS_slk m P' bs.
Proof.
  intros m P' bs (sl & Hb & Hl). exists (firstn (Z.to_nat ((- (P' + zlen bs + 1)) mod 8)) sl). split.
  - rewrite <- (firstn_skipn (Z.to_nat ((- (P' + zlen bs + 1)) mod 8)) sl) in Hb.
    exact (proj1 (proj1 (bytes_at_app bsegs _ _ _ _) Hb)).
  - rewrite firstn_length. pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)). lia.
Qed.

Lemma goS_slack : forall m P' bs, goS_slk m P' bs -> str_slackA m P' bs.
Proof. intros m P' bs (sl & Hb & Hl). exists sl. split; [exact Hb| lia]. Qed.

Lemma goS_slk_hi : forall P' (bs : list Z), P' mod 8 = 0 -> zlen bs < 16 ->
  P' + zlen bs + 1 + (- (P' + zlen bs + 1)) mod 8 <= P' + 16.
Proof.
  intros P' bs H8 Hl. assert (0 <= zlen bs) by (unfold zlen; lia).
  pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)). lia.
Qed.

Lemma goS_slk_munch : forall W m m' P' (bs : list Z), goS_slk m P' bs -> munch W m m' -> P' mod 8 = 0 -> zlen bs < 16 ->
  disjoint_from W P' 16 -> goS_slk m' P' bs.
Proof.
  intros W m m' P' bs (sl & Hb & Hl) MU H8 Hz HD. exists sl. split; [| exact Hl].
  apply (bytes_at_transport bsegs W m m' _ _ Hb MU). rewrite Hl. pose proof (goS_slk_hi P' bs H8 Hz).
  assert (0 <= zlen bs) by (unfold zlen; lia). pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)).
  clear -HD H H0 H1. induction W as [|[l h] W IH]; cbn [disjoint_from] in *; [exact I|].
  destruct HD as [H2 HW]. split; [lia| exact (IH HW)].
Qed.

Lemma goS_slk_frame : forall st st' m m' sp X P' (bs : list Z), goS_slk m P' bs -> frame c st st' m m' sp X ->
  client c st sp P' 16 -> (forall x, P' <= x < P' + 16 -> outside X x) -> P' mod 8 = 0 -> zlen bs < 16 ->
  goS_slk m' P' bs.
Proof.
  intros st st' m m' sp X P' bs (sl & Hb & Hl) Hf Hcl HX H8 Hz. exists sl. split; [| exact Hl].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. rewrite Hl in Hx. pose proof (goS_slk_hi P' bs H8 Hz).
  assert (0 <= zlen bs) by (unfold zlen; lia). pose proof (Z.mod_pos_bound (- (P' + zlen bs + 1)) 8 ltac:(lia)).
  exact (Hclkeep c st st' m m' sp X P' 16 x Hf Hcl ltac:(lia) ltac:(apply HX; lia)).
Qed.

(** The stack guard's cell across a call. *)
Lemma goS_ssp_frame : forall st st' m m' sp X, frame c st st' m m' sp X ->
  (forall x, D_iface.SSP_GUARD <= x < D_iface.SSP_GUARD + 8 -> outside X x) ->
  (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) -> (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g]).
Proof.
  intros st st' m m' sp X Hf HX (g & Hwf & Hb). exists g. split; [exact Hwf|].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. rewrite (cells_bytes_length _ Hwf) in Hx.
  cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c st st' m m' sp X D_iface.SSP_GUARD 8 x Hf (Hcl_ssp c st sp) ltac:(lia) ltac:(apply HX; lia)).
Qed.


Lemma goS_fs_pos : forall k, 0 < fs_size k.
Proof.
  intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma goS_mcost : forall n, 0 < n <= 64512 -> mcost n = mcost 1.
Proof. intros n Hn. unfold mcost. replace (n <=? 64512) with true by (symmetry; apply Z.leb_le; lia). reflexivity. Qed.

(** gz_open's model after a mode it opens with (GzLib.gz_open's text from there, fd = -1; plain's go_k_path). *)
Definition goM_k (path : list Z) (p : ptr) (pm : gzmode) : M St (option G) :=
  let direct := if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm in
  gbind gops (gmalloc gops (zlen path + 1)) (fun pp =>
  match pp with
  | None => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)
  | Some q =>
      gbind gops (c_open gops path (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) 438)
        (fun rfd =>
      match rfd with
      | inr _ => gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None))
      | inl fd' =>
          let g0 : G := goM_g p q path (pm_mode pm) fd' direct 0 0 (pm_level pm) (pm_strategy pm) in
          gbind gops (if pm_mode pm =? GZ_APPEND then
                        gbind gops (c_lseek gops fd' 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g0))
                      else gret gops g0) (fun g1 =>
          gbind gops (if g_mode g1 =? GZ_READ then
                        gbind gops (c_lseek gops fd' 0 SEEK_CUR) (fun r =>
                        gret gops (set_start (match r with inl o => o | inr _ => 0 end) g1))
                      else gret gops g1) (fun g2 =>
          gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3))))
      end)
  end).

(** A contract of a pure return gives its value back in R. *)
Lemma goS_cc_retv : forall {X : Type} pc stk fk cr lv O (v : X) Xs K O' pre Bs R,
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O (mret v) Xs K O' pre Bs R ->
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O (mret v) Xs K O' pre Bs
    (fun r s' m' a0' => r = v /\ R r s' m' a0').
Proof.
  intros X pc stk fk cr lv O v Xs K O' pre Bs R HC ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m c1 s lo1 Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  pose proof (HC ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1
                m c1 s lo1 Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA) as H.
  intros Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp' & Ho & (Σ' & HA' & Hrest)). exists a, s', mo1. split; [exact Hp'|].
  split; [exact Ho|].
  assert (Ea : a = v).
  { cbn in Hp'. destruct Hp' as (E1 & E2 & E3).
    first [injection E1 as Ev _; congruence | injection E2 as Ev _; congruence | injection E3 as Ev _; congruence]. }
  exists Σ'. split; [| exact Hrest]. eapply (asta_mono RT); [exact HA'|]. intros ms (Hpost & Haft). split; [| exact Haft].
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & E & Hfc2
                     & Henv2 & Hfr2 & Hkp2 & HR).
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2, m2.
  split; [exact E|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact Hkp2|].
  split; [exact Ea| exact HR].
Qed.

(** A pure model step costs no bit. *)
Lemma goS_ret_bind : forall k {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMAWk k (f a) s Q cf -> implMAWk k (mbind (mret a) f) s Q cf.
Proof. intros k X Y a f s Q cf H. exact H. Qed.

Lemma goS_ret_unbind : forall k {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMAWk k (mbind (mret a) f) s Q cf -> implMAWk k (f a) s Q cf.
Proof. intros k X Y a f s Q cf H. exact H. Qed.

(** A return with no machine step. *)
Lemma goS_wk_ret : forall {X} (a : X) s (Q : X -> St -> config -> Prop) cf, Q a s cf -> implMAWk 0 (mret a) s Q cf.
Proof.
  intros X a s Q cf H. apply (implMAWk_of_implMA bsegs nstep obsF).
  - intros tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - exact (implMA_ret bsegs node nstep obsF wk_obsF_refl a s Q cf H).
Qed.

(** gz_reset on a handle with no message: no machine step, no bit (plain go_reset_ok (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenP.v)). *)
Lemma goS_reset : forall j (g : G) s Q cf, g_msg g = None ->
  implMAWk j (gret gops (Some (goM_reset g))) s Q cf ->
  implMAWk j (gbind gops (gz_reset gops g) (fun g3 => gret gops (Some g3))) s Q cf.
Proof.
  intros j g s Q cf Hm H. rewrite GBIND.
  apply (wk_bind0 nstep Hnobs j (gz_reset gops g) _ s (fun a s' c' => a = goM_reset g /\ s' = s /\ c' = cf) Q cf).
  - unfold gz_reset. cbv zeta. rewrite GBIND.
    apply (wk_bind0 nstep Hnobs 0 _ _ s
             (fun a s' c' => set_ain 0 (set_pos 0 a) = goM_reset g /\ s' = s /\ c' = cf) _ cf).
    + unfold gz_error.
      replace (g_msg (set_skip14 0 (set_again 0 (if g_mode (set_past 0 (set_have 0 g)) =? GZ_READ
                                  then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                                  else set_reset 0 (set_past 0 (set_have 0 g)))))) with (@None (ptr * list Z))
        by (destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); symmetry; exact Hm).
      cbv iota. rewrite GBIND, GRET. apply goS_ret_bind. cbv beta zeta iota. rewrite GRET.
      apply goS_wk_ret. split; [reflexivity| split; reflexivity].
    + intros a s' c' (Ea & -> & ->). rewrite GRET. apply goS_wk_ret. split; [exact Ea| split; reflexivity].
  - intros a s' c' (-> & -> & ->). exact H.
Qed.

(** gz_open's return with the handle: gzopen_stmtAW's post for [Some g] (plain go_gzf of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzOpenP.v). *)
Lemma goS_fin : forall (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) (Σ : rts RT) (st : St)
    (m : mem) (j0 k8 k16 k24 k32 : list byte) (w68 w72 w80 w88 w104 : word) (J : goA_junk)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F2 : bvmap 5 word) (fc2 : bv 32) (c3 : config),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p) (goA_fin md fd dir lvl strat (addr q) w68 w72 w80 w88 w104 J) ->
  0 < addr p -> addr p + 248 <= lo -> 0 < addr q -> addr q + (zlen path + 1) <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  (md = GZ_READ \/ md = GZ_WRITE) -> 0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> 0 <= start < 2 ^ 63 ->
  -1 <= lvl <= 9 -> 0 <= strat <= 4 -> Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  (md = GZ_READ -> w68 = wz (-1) /\ jk = -1 /\ w72 = wz LOOK /\ w80 = wz start /\ w88 = wz 0) ->
  (md <> GZ_READ -> w104 = wz 0 /\ start = 0 /\ jk = 0) -> (md = GZ_READ -> (dir = 1 \/ dir = -1) /\ jk = -1) ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc2 ->
  ASTA RT Σ (fun _ => True)
    (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9
                 cs10 cs11 t3 t4 t5 t6) F2 (ret_pc cra) fc2 None m (seg_rom bsegs))) c3 ->
  goQ (Some (goM_g p q path md fd dir jk start lvl strat)) st c3.
Proof.
  intros p q path md fd dir jk start lvl strat Σ st m j0 k8 k16 k24 k32 w68 w72 w80 w88 w104 J t0 t1 t2 a1 a2 a3 a4 a5
    a6 a7 t3 t4 t5 t6 F2 fc2 c3 HI FR EN HQ HC Hp0 Hp1 Hq0 Hq1 Hpq Hmd Hfd Hdir Hst Hlvl Hstrat Hch Hpl Hrd Hwr Hrdd Hcr
    Hlv Hfc2 HA3.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (Henv3 & Hfr3 & Hmi3 & HART3 & Hst3 & Hl3 & Hcl3 & Hcf3 & Hbd3 & Efr3 & Esp3 & Evsh3 & Hlk3).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add goA_fr1] in Hsfr.
  change (Z.of_nat 176) with 176 in Hsfr. replace (usp + -176 + 176) with usp in Hsfr by lia.
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof (Hstk_c CMalloc). pose proof (Hcstk CMalloc).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  exists Σ. split.
  { eapply (asta_mono RT); [exact HA3|]. intros ms <-. split.
    - exists t0, t1, t2, (wz (addr p)), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F2, fc2, m.
      split; [reflexivity|]. split; [exact Hfc2|].
      split.
      { split; [| split; [exact HTP| split; [exact (Permutation_Forall (perm_swap _ _ _) Hl3)| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]].
        pose proof ENV0 as (Henv0 & _).
        apply (Lperm c st m [(q, zlen path + 1); (p, GZ_STATE_SIZE)] _ (wz usp) tp lo (perm_swap _ _ _)). apply (Lpop c st m _ (wz usp) (wz (usp + -176)) tp lo s0st m0 [] Henv3 Henv0); rewrite E176, Eu; [lia|].
        exact Hsfr. }
      split; [exact Hfr3|]. split; [apply keeps_nil|].
      destruct (@goM_open_ok ptr DS IS p q path md fd dir jk start lvl strat Hmd Hrdd ltac:(lia)) as [Hok Hapi].
      destruct (@goM_fresh ptr DS IS p q path md fd dir jk start lvl strat Hmd) as (Hmo & Hsz & Hpot).
      split.
      { exists (addr p). split; [| reflexivity].
        apply (goM_gzf addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks st m p q path md fd dir jk start lvl strat
                 (ga8 J) (ga48 J) (ga56 J) w68 w72 w80 w88 w104 (ga136 J) (ga152 J) (ga160 J) (ga168 J) (ga176 J)
                 (ga4 J) (ga108 J) (ga124 J) (ga148 J) (ga172 J) (ga184 J)); try assumption; try lia.
        cbn [fp_of map fst snd]. constructor; [cbn [fst snd]; unfold GZ_STATE_SIZE; lia| constructor]. }
      split; [exact Hok|]. split; [exact Hmo|]. split; [exact Hapi|].
      split; [destruct EN as [v Hv]; exists v; unfold D_defs.ERRNO_A; exact Hv|].
      split; [exact Hsz| exact Hpot].
    - cbn [ms_mem]. split; [exact HART3|]. split; [exact Hmi3|]. rewrite Eu.
      apply (stk_merge bsegs m lo (usp + -176) usp); [exact Hst3| exact Hsfr| lia]. }
  split; [exact Efr3|]. split; [exact Hcr|]. split; [exact Esp3|]. split; [exact Evsh3|].
  split; [exact Hlv| exact (live_keep_perm_r addr _ _ _ _ _ (perm_swap _ _ _) Hlk3)].
Qed.

(** At gz_open's return after its tail's stores into the state block ([goA_ret]): the post. *)
Lemma goS_aret : forall (p q : ptr) (path : list Z) (md fd dir jk start lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (w68 w72 w80 w88 w104 : word) (J : goA_junk) (PMc : Model -> Prop) (mo : Model)
    (F' : bvmap 5 word) (fc' : bv 32) (c3 : config),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p + 248 <= lo -> 0 < addr q -> addr q + (zlen path + 1) <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  (md = GZ_READ \/ md = GZ_WRITE) -> 0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> 0 <= start < 2 ^ 63 ->
  -1 <= lvl <= 9 -> 0 <= strat <= 4 -> Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  (md = GZ_READ -> w68 = wz (-1) /\ jk = -1 /\ w72 = wz LOOK /\ w80 = wz start /\ w88 = wz 0) ->
  (md <> GZ_READ -> w104 = wz 0 /\ start = 0 /\ jk = 0) -> (md = GZ_READ -> (dir = 1 \/ dir = -1) /\ jk = -1) ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' ->
  ASTA RT Σ (pin PMc mo) (goA_ret usp (addr p) cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F' fc'
                            (wz (addr p)) m (goA_fin md fd dir lvl strat (addr q) w68 w72 w80 w88 w104 J)) c3 ->
  goQ (Some (goM_g p q path md fd dir jk start lvl strat)) st c3.
Proof.
  intros p q path md fd dir jk start lvl strat Σ st m j0 k8 k16 k24 k32 w68 w72 w80 w88 w104 J PMc mo F' fc' c3
    HI FR EN HQ HinL HA0 HAlo Hq0 Hq1 Hpq Hmd Hfd Hdir Hst Hlvl Hstrat Hch Hpl Hrd Hwr Hrdd Hcr Hlv Hfc HA3.
  pose proof HI as (Henv & Hfr & Hmi & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_live_range RT AF Σ m (addr p) 248 HART HinL) as (_ & _ & HAseg). unfold SEGTOP_A in HAseg.
  destruct (GzWalkAS.asta_eq RT Σ _ _ c3 HA3) as (ms & Hret & HAe).
  destruct Hret as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & HC'
                    & MU & WM & MI').
  pose proof (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ st m m'
                (addr p) 248 HI ltac:(cbn; right; left; reflexivity) HinL MU WM MI' ltac:(lia) LOW ltac:(lia)) as HI'.
  assert (FR' : rw_cells bsegs m' (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
  { apply (rw_cells_transport bsegs _ m m' _ _ FR MU WM). cbn [disjoint_from]. split; [right; lia| exact I]. }
  assert (EN' : errno_cellA m').
  { apply (errno_munch m m' _ EN MU WM). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
  assert (HQ' : u8arr bsegs m' (addr q) (gz_bytes (path ++ [0]))).
  { apply (u8arr_transport bsegs _ m m' _ _ HQ MU WM). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
  exact (goS_fin p q path md fd dir jk start lvl strat Σ st m' j0 k8 k16 k24 k32 w68 w72 w80 w88 w104 J t0' t1' t2' a1' a2' a3'
           a4' a5' a6' a7' t3' t4' t5' t6' F' fc' c3 HI' FR' EN' HQ' HC' HA0 HAlo Hq0 Hq1 Hpq Hmd Hfd Hdir Hst Hlvl
           Hstrat Hch Hpl Hrd Hwr Hrdd Hcr Hlv Hfc (asta_true RT Σ _ _ c3 HAe)).
Qed.

(** A write handle at gz_reset's tail (0x87810): gz_reset (pure), the tail's stores, the epilogue, the post. *)
Lemma goS_tailW : forall (p q : ptr) (path : list Z) (fd dir lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk)
    (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p) (goA_mid GZ_WRITE dir lvl strat (wz fd) (addr q) J) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  0 <= fd < 2 ^ 31 -> (dir = -1 \/ dir = 0 \/ dir = 1) -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
  Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) s1 (wz (addr p)) a1 a2
                             a3 a4 a5 a6 a7 (wz (addr p + 24)) s3 s4 s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_WT) fc' None m (seg_rom bsegs))) cf ->
  implMAWk 0 (gbind gops (gz_reset gops (goM_g p q path GZ_WRITE fd dir 0 0 lvl strat)) (fun g3 => gret gops (Some g3)))
    st goQ cf.
Proof.
  intros p q path fd dir lvl strat Σ st m j0 k8 k16 k24 k32 J ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10
    s11 t3 t4 t5 t6 PMc cf F' fc' HI FR EN HQ HC HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hdir Hlvl Hstrat Hch Hpl Hcr Hlv Hfc
    Hms HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  apply goS_reset; [reflexivity|]. rewrite GRET.
  change (goM_reset (goM_g p q path GZ_WRITE fd dir 0 0 lvl strat))
    with (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat).
  eapply (wk_ret_evt RT AF nstep _ st goQ Σ PMc (cfg_model cf) _ _ cf Hms (asta_pin RT Σ PMc _ cf HA)).
  { intros ms <-. eapply goA_w6t; eassumption. }
  intros c3 HA3.
  exact (goS_aret p q path GZ_WRITE fd dir 0 0 lvl strat Σ st m j0 k8 k16 k24 k32 (ga68 J) (ga72 J) (ga80 J) (ga88 J)
           (wz 0) J PMc (cfg_model cf) F' fc' c3 HI FR EN HQ HinL HA0 HAlo Hq0 Hq1 Hpq (or_intror eq_refl) Hfd Hdir
           ltac:(lia) Hlvl Hstrat Hch Hpl ltac:(unfold GZ_WRITE, GZ_READ; intros E; lia)
           (fun _ => conj eq_refl (conj eq_refl eq_refl))
           ltac:(unfold GZ_WRITE, GZ_READ; intros E; lia) Hcr Hlv Hfc HA3).
Qed.

(** The world across stores into the state block only. *)
Lemma goS_wA : forall (p q : ptr) (path : list Z) (Σ : rts RT) (st : St) (m m' : mem) (j0 k8 k16 k24 k32 : list byte),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> addr p + 248 <= lo ->
  (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  munch [(addr p, addr p + 248)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m'
  /\ rw_cells bsegs m' (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)
  /\ errno_cellA m' /\ u8arr bsegs m' (addr q) (gz_bytes (path ++ [0])).
Proof.
  intros p q path Σ st m m' j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU WM MI'.
  pose proof HI as (Henv & Hfr & Hmi & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_live_range RT AF Σ m (addr p) 248 HART HinL) as (HA0 & _ & HAseg). unfold SEGTOP_A in HAseg.
  split; [exact (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ st m m'
                   (addr p) 248 HI ltac:(cbn; right; left; reflexivity) HinL MU WM MI' ltac:(lia) LOW ltac:(lia))|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ FR MU WM); cbn [disjoint_from]; split; [right; lia| exact I]|].
  split; [apply (errno_munch m m' _ EN MU WM); cbn [disjoint_from]; unfold TP_A; split; [lia| exact I]|].
  apply (u8arr_transport bsegs _ m m' _ _ HQ MU WM). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I].
Qed.

(** gz_open's model after open gave [fd] (goM_k's [inl fd'] branch, the start 0). *)
Definition goM_ok (p q : ptr) (path : list Z) (md fd dir lvl strat : Z) : M St (option G) :=
  let g0 : G := goM_g p q path md fd dir 0 0 lvl strat in
  gbind gops (if md =? GZ_APPEND then
                gbind gops (c_lseek gops fd 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g0))
              else gret gops g0) (fun g1 =>
  gbind gops (if g_mode g1 =? GZ_READ then
                gbind gops (c_lseek gops fd 0 SEEK_CUR) (fun r =>
                gret gops (set_start (match r with inl o => o | inr _ => 0 end) g1))
              else gret gops g1) (fun g2 =>
  gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3)))).

(** From open's return with [fd] (0x877a8): the fd field, by the mode: READ's lseek(SEEK_CUR), APPEND's
    lseek(SEEK_END), gz_reset, the epilogue, the post. *)
Lemma goS_ok : forall (p q : ptr) (path : list Z) (md fd dir lvl strat : Z) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk)
    (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop)
    (cf : config) (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  errno_cellA m -> u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  rw_cells bsegs m (addr p) (goA_full md dir lvl strat (goA_set32 J (wz (addr q)))) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  0 <= fd < 2 ^ 31 -> (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) -> (dir = -1 \/ dir = 0 \/ dir = 1) ->
  (md = GZ_READ -> dir = 1 \/ dir = -1) -> -1 <= lvl <= 9 -> 0 <= strat <= 4 ->
  Forall (fun ch => 0 < ch < 256) path -> zlen path < 16 ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) s1 (wz fd) a1 a2 a3 a4
                             a5 a6 a7 (wz (addr p + 24)) s3 s4 (wz (addr p)) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_RO) fc' None m (seg_rom bsegs))) cf ->
  implMAWk 0 (goM_ok p q path md fd dir lvl strat) st goQ cf.
Proof.
  intros p q path md fd dir lvl strat Σ st m j0 k8 k16 k24 k32 J ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10
    s11 t3 t4 t5 t6 PMc cf F' fc' HI FR EN HQ HC HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hmd Hdir Hrdd Hlvl Hstrat Hch Hpl Hcr
    Hlv Hfc Hfdo Hms HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CLseek) as HsL. pose proof (Hcstk CLseek) as HcL.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (HXe : forall x, usp + -176 <= x < usp -> outside ERRNO_IV x)
    by (intros x Hx; cbn [outside ERRNO_IV]; unfold TP_A; split; [lia| exact I]).
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. eapply goA_w6k; eassumption. }
  intros ms1 c1 Hpost HA1. unfold goA_w6k_post in Hpost.
  unfold goM_ok. cbv zeta.
  destruct Hmd as [Em|[Em|Em]]; subst md.
  - (* READ: lseek(fd, 0, SEEK_CUR) -> start, gz_reset, the tail *)
    pose proof (Hrdd eq_refl) as Ed.
    rewrite Z.eqb_refl in Hpost. cbv iota in Hpost.
    destruct Hpost as (a3' & a4' & m1 & Ems & HC1 & MU1 & WM1 & MI1). subst ms1.
    destruct (goS_wA p q path Σ st m m1 j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU1 WM1 MI1)
      as (HI1 & FR1 & EN1 & HQ1).
    pose proof HI1 as (Henv1 & Hfr1 & _ & HART1 & Hst1 & _ & _ & _ & _ & Efr1 & Esp1 & Evsh1 & _).
    replace (GZ_READ =? GZ_APPEND) with false by reflexivity. cbv iota.
    rewrite GBIND, GRET. apply goS_ret_bind. cbv beta.
    replace (g_mode (@goM_g ptr DS IS p q path GZ_READ fd dir 0 0 lvl strat) =? GZ_READ) with true by reflexivity.
    cbv iota.
    rewrite GBIND.
    apply (wk_bind0 nstep Hnobs 0 _ _ st
             (fun g2 s' c' => exists start, g2 = @goM_g ptr DS IS p q path GZ_READ fd dir 0 start lvl strat
                /\ implMAWk 0 (gbind gops (gz_reset gops (@goM_g ptr DS IS p q path GZ_READ fd dir 0 start lvl strat))
                                 (fun g3 => gret gops (Some g3))) s' goQ c') _ c1).
    2: { intros g2 s' c' (start & -> & H). exact H. }
    rewrite GBIND.
    replace GOA_LSEEK with (cpc_of CLseek) in HA1 by (rewrite Hcpc_l; reflexivity).
    eapply (wk_callA0 RT nstep Hnobs).
    1: exact (Hlseek [(q, zlen path + 1); (p, GZ_STATE_SIZE)] fd 0 SEEK_CUR ltac:(unfold in_int; lia)
                ltac:(unfold SEEK_CUR; lia) ltac:(lia)).
    16: exact HA1.
    + intros mo. exact (NB_LSEEK fd 0 SEEK_CUR st mo).
    + exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
    + split; [unfold gzw; rewrite Z.mod_small by lia; reflexivity|]. split; [reflexivity|].
      split; [reflexivity| exact EN1].
    + constructor.
    + rewrite E176. lia.
    + rewrite E176. exact U16'.
    + exact Hfc.
    + exact (pin_fdfs_only PMc _ Hfdo).
    + exact (pin_mat_stable PMc _ Hms).
    + exact HART1.
    + split; [rewrite E176; exact Hst1|]. split; [rewrite Esp1; exact LOW0|].
      split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
    + rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh1). lia.
    + rewrite Efr1. lia.
    + pose proof CRB0. lia.
    + pose proof LVB0. lia.
    + intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
      destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
      destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
      destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
      rewrite (ret_pc_even GOA_RLS_C) in HAe by (unfold GOA_RLS_C; lia).
      pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                    m1 m2 ERRNO_IV HI1 Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
      pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) HXe) as FR2.
      assert (HC2 : rw_cells bsegs m2 (addr p) (goA_mid GZ_READ dir lvl strat (wz fd) (addr q) J)).
      { apply (rw_cells_agree bsegs m1 m2 _ _ HC1).
        change (Z.of_nat (cells_size (goA_mid GZ_READ dir lvl strat (wz fd) (addr q) J))) with 248.
        eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
      assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
      { apply (u8arr_agree bsegs m1 m2 _ _ HQ1). rewrite goA_len.
        eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
      destruct HR as [Hr EN2].
      rewrite GRET. apply goS_wk_ret.
      exists (match r with inl o => o | inr _ => 0 end). split; [reflexivity|].
      assert (Hst0 : 0 <= match r with inl o => o | inr _ => 0 end < 2 ^ 63)
        by (destruct r as [o|o]; [destruct Hr; lia| lia]).
      apply goS_reset; [reflexivity|]. rewrite GRET.
      change (goM_reset (@goM_g ptr DS IS p q path GZ_READ fd dir 0 (match r with inl o => o | inr _ => 0 end) lvl
                                strat))
        with (@goM_g ptr DS IS p q path GZ_READ fd dir (-1) (match r with inl o => o | inr _ => 0 end) lvl strat).
      eapply (wk_ret_evt RT AF nstep _ st' goQ Σ' (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                (asta_pin RT Σ' _ _ cf' HAe)).
      { intros ms <-. assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp1; exact LOW0).
        pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _).
        assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
          by (inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
        eapply goA_w6r; eassumption. }
      intros c3 HA3.
      pose proof Hlv' as Hlv''. cbn [Nat.add] in Hlv''.
      exact (goS_aret p q path GZ_READ fd dir (-1) (match r with inl o => o | inr _ => 0 end) lvl strat Σ' st' m2 j0 k8
               k16 k24 k32 (wz (-1)) (wz LOOK) (wz (match r with inl o => o | inr _ => 0 end)) (wz 0) (ga104 J) J
               (fun _ => True) (cfg_model cf') F2 fc2 c3 HI2 FR2 EN2 HQ2
               ltac:(pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2';
                     assumption)
               HA0 HAlo Hq0 Hq1 Hpq (or_introl eq_refl) Hfd Hdir Hst0 Hlvl Hstrat Hch Hpl
               (fun _ => conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))
               ltac:(intros E; exfalso; exact (E eq_refl)) (fun _ => conj Ed eq_refl) ltac:(lia) ltac:(lia) Hfc2 HA3).
  - (* WRITE: gz_reset's tail *)
    replace (GZ_WRITE =? GZ_READ) with false in Hpost by reflexivity.
    replace (GZ_WRITE =? GZ_APPEND) with false in Hpost by reflexivity. cbv iota in Hpost.
    destruct Hpost as (a1' & a2' & a3' & a4' & m1 & Ems & HC1 & MU1 & WM1 & MI1). subst ms1.
    destruct (goS_wA p q path Σ st m m1 j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU1 WM1 MI1)
      as (HI1 & FR1 & EN1 & HQ1).
    replace (GZ_WRITE =? GZ_APPEND) with false by reflexivity. cbv iota.
    rewrite GBIND, GRET. apply goS_ret_bind. cbv beta.
    replace (g_mode (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat) =? GZ_READ) with false by reflexivity.
    cbv iota. rewrite GBIND, GRET. apply goS_ret_bind. cbv beta.
    exact (goS_tailW p q path fd dir lvl strat Σ st m1 j0 k8 k16 k24 k32 J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (pin PMc (cfg_model cf)) c1 F' fc' HI1 FR1 EN1 HQ1 HC1 HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hfd Hdir Hlvl Hstrat
             Hch Hpl Hcr Hlv Hfc (pin_mat_stable PMc _ Hms) HA1).
  - (* APPEND: lseek(fd, 0, SEEK_END), mode := WRITE, gz_reset's tail *)
    replace (GZ_APPEND =? GZ_READ) with false in Hpost by reflexivity.
    rewrite Z.eqb_refl in Hpost. cbv iota in Hpost.
    destruct Hpost as (a3' & a4' & m1 & Ems & HC1 & MU1 & WM1 & MI1). subst ms1.
    destruct (goS_wA p q path Σ st m m1 j0 k8 k16 k24 k32 HI FR EN HQ HinL HAlo Hpq MU1 WM1 MI1)
      as (HI1 & FR1 & EN1 & HQ1).
    pose proof HI1 as (Henv1 & Hfr1 & _ & HART1 & Hst1 & _ & _ & _ & _ & Efr1 & Esp1 & Evsh1 & _).
    rewrite Z.eqb_refl. cbv iota.
    rewrite GBIND.
    apply (wk_bind0 nstep Hnobs 0 _ _ st
             (fun g1 s' c' => g1 = @goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat
                /\ implMAWk 0 (gbind gops (gz_reset gops (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat))
                                 (fun g3 => gret gops (Some g3))) s' goQ c') _ c1).
    2: { intros g1 s' c' (-> & H). cbv beta.
         replace (g_mode (@goM_g ptr DS IS p q path GZ_WRITE fd dir 0 0 lvl strat) =? GZ_READ) with false
           by reflexivity.
         cbv iota. rewrite GBIND, GRET. apply goS_ret_bind. exact H. }
    rewrite GBIND.
    replace GOA_LSEEK with (cpc_of CLseek) in HA1 by (rewrite Hcpc_l; reflexivity).
    eapply (wk_callA0 RT nstep Hnobs).
    1: exact (Hlseek [(q, zlen path + 1); (p, GZ_STATE_SIZE)] fd 0 SEEK_END ltac:(unfold in_int; lia)
                ltac:(unfold SEEK_END; lia) ltac:(lia)).
    16: exact HA1.
    + intros mo. exact (NB_LSEEK fd 0 SEEK_END st mo).
    + exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
    + split; [unfold gzw; rewrite Z.mod_small by lia; reflexivity|]. split; [reflexivity|].
      split; [reflexivity| exact EN1].
    + constructor.
    + rewrite E176. lia.
    + rewrite E176. exact U16'.
    + exact Hfc.
    + exact (pin_fdfs_only PMc _ Hfdo).
    + exact (pin_mat_stable PMc _ Hms).
    + exact HART1.
    + split; [rewrite E176; exact Hst1|]. split; [rewrite Esp1; exact LOW0|].
      split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
    + rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh1). lia.
    + rewrite Efr1. lia.
    + pose proof CRB0. lia.
    + pose proof LVB0. lia.
    + intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
      destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
      destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
      destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
      rewrite (ret_pc_even GOA_RLS_E) in HAe by (unfold GOA_RLS_E; lia).
      pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                    m1 m2 ERRNO_IV HI1 Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
      pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) HXe) as FR2.
      assert (HC2 : rw_cells bsegs m2 (addr p) (goA_mid GZ_APPEND dir lvl strat (wz fd) (addr q) J)).
      { apply (rw_cells_agree bsegs m1 m2 _ _ HC1).
        change (Z.of_nat (cells_size (goA_mid GZ_APPEND dir lvl strat (wz fd) (addr q) J))) with 248.
        eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
      assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
      { apply (u8arr_agree bsegs m1 m2 _ _ HQ1). rewrite goA_len.
        eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
      destruct HR as [_ EN2].
      assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
        by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2';
            assumption).
      rewrite GRET. apply goS_wk_ret. split; [reflexivity|].
      eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ' (fun _ => True) (cfg_model cf')).
      { exact mat_stable_true. }
      { exact (asta_pin RT Σ' _ _ cf' HAe). }
      { intros ms <-. assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp1; exact LOW0).
        eapply goA_w6e; eassumption. }
      intros c3 HA3.
      destruct (GzWalkAS.asta_eq RT Σ' _ _ c3 HA3) as (ms3 & Hw & HA3e).
      destruct Hw as (a1'' & m3 & -> & HC3 & MU3 & WM3 & MI3).
      destruct (goS_wA p q path Σ' st' m2 m3 j0 k8 k16 k24 k32 HI2 FR2 EN2 HQ2 HinL2 HAlo Hpq MU3 WM3 MI3)
        as (HI3 & FR3 & EN3 & HQ3).
      exact (goS_tailW p q path fd dir lvl strat Σ' st' m3 j0 k8 k16 k24 k32 J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               _ _ _ (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 HI3 FR3 EN3 HQ3 HC3 HinL2 HA0 HA16 HAlo Hq0 Hq1 Hpq
               Hfd Hdir Hlvl Hstrat Hch Hpl ltac:(lia) ltac:(lia) Hfc2 (pin_mat_stable _ _ mat_stable_true) HA3e).
Qed.

(** gz_open's model from the open on (goM_k's [Some q] branch, fd = -1). *)
Definition goM_open (p q : ptr) (path : list Z) (pm : gzmode) : M St (option G) :=
  gbind gops (c_open gops path (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) 438)
    (fun rfd =>
  match rfd with
  | inr _ => gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None))
  | inl fd' => goM_ok p q path (pm_mode pm) fd' (goA_dir pm) (pm_level pm) (pm_strategy pm)
  end).

(** From snprintf's return (0x8771c): open's flags, open(path, flags, 0666) (its one bit), then the fail path (free
    the copy and the state) or [goS_ok]. *)
Lemma goS_open : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  obsF mo0 (cfg_model cf) ->
  (forall cfo, obsF mo0 (cfg_model cfo) ->
     kb = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm)
                                                                  (pm_nonblock pm))
                                                        O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat) ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm)) a0 a1
                             a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) s7
                             (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                        F' (wz GOA_RP) fc' None m (seg_rom bsegs))) cf ->
  implMAWk kb (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s11 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPcl HPin HP1 HP2 HP8 HPL HQ HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv Hfc
    Hfdo Hms Ho KB HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c COpen) as HsO. pose proof (Hcstk COpen) as HcO.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (HXe : forall x, usp + -176 <= x < usp -> outside ERRNO_IV x)
    by (intros x Hx; cbn [outside ERRNO_IV]; unfold TP_A; split; [lia| exact I]).
  destruct Hpm as [Hmd0 Hdr0]. unfold goA_rej in Hrej. apply orb_false_elim in Hrej as [Er1 Er2].
  assert (Hmd : pm_mode pm = GZ_READ \/ pm_mode pm = GZ_WRITE \/ pm_mode pm = GZ_APPEND).
  { destruct Hmd0 as [E|E]; [rewrite E in Er1; discriminate| exact E]. }
  (* the flags, to open's entry *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. eapply (goA_w5c RT AF lo usp P (addr p)); try eassumption.
    - split; [exact Hmd0| exact Hdr0].
    - unfold goA_rej. rewrite Er1, Er2. reflexivity. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
  rewrite (KB c1 (obsF_trans' _ _ _ Ho Ho1)).
  unfold goM_open. replace (-1 >? -1) with false by reflexivity. cbv iota. rewrite GBIND.
  replace GOA_OPEN with (cpc_of COpen) in HA1 by (rewrite Hcpc_o; reflexivity).
  eapply (wk_callAW RT nstep Hnobs env frame addr cl_live cl_frames
            (fun cf0 => if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm)
                                                                   (pm_excl pm) (pm_nonblock pm)) O_LARGEFILE)) (cfg_model cf0)
                        then 1%nat else 0%nat)).
  1: exact (Hopen [(q, zlen path + 1); (p, GZ_STATE_SIZE)] P path (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm) fP kP
              Hmd HPL).
  15: exact HA1.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HPc|].
    split; [exact HPcl|]. split; [exact HPin|]. split; [exact HP1|]. split; [exact HP2|]. split; [exact HP8|].
    split; [exact EN| exact SSP].
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc _ Hfdo).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RO) in HAe by (unfold GOA_RO; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 ERRNO_IV HI Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) HXe) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
    { apply (u8arr_agree bsegs m m2 _ _ HQ). rewrite goA_len.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
    destruct HR as [Hr EN2].
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp; exact LOW0).
    pose proof HART2 as HART2'.
    destruct r as [fd|e]; cbv iota.
    + (* open gave fd *)
      destruct Hr as [-> Hfd].
      assert (Hdir : goA_dir pm = -1 \/ goA_dir pm = 0 \/ goA_dir pm = 1).
      { unfold goA_dir. destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 0)); [right; right; reflexivity|].
        destruct Hdr0 as [E|[E|E]]; rewrite E; auto. }
      assert (Hrdd : pm_mode pm = GZ_READ -> goA_dir pm = 1 \/ goA_dir pm = -1).
      { intros E. unfold goA_dir. rewrite E, Z.eqb_refl. cbn [andb].
        destruct Hdr0 as [D|[D|D]]; rewrite D; cbn [Z.eqb Pos.eqb]; [left; reflexivity| | right; reflexivity].
        rewrite E, D in Er1. cbn in Er1. discriminate Er1. }
      destruct Hlv0 as [Hlvl Hstrat].
      exact (goS_ok p q path (pm_mode pm) fd (goA_dir pm) (pm_level pm) (pm_strategy pm) Σ' st' m2 j0 k8 k16 k24 k32 J
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 EN2 HQ2 HC2 HinL2 HA0 HA16
               HAlo Hq0 Hq1 Hpq Hfd Hmd Hdir Hrdd Hlvl Hstrat (proj2 HPc) HPL ltac:(lia) ltac:(lia) Hfc2
               fdfs_only_true mat_stable_true (asta_true RT Σ' _ _ cf' HAe)).
    + (* open failed: free(q), free(state), NULL *)
      subst h0.
      eapply (wk_evt RT AF nstep Hnobs 0 _ _ _ Σ' (fun _ => True) (cfg_model cf')).
      { exact mat_stable_true. }
      { exact (asta_pin RT Σ' _ _ cf' HAe). }
      { intros ms <-. eapply goA_w6f; eassumption. }
      intros c3 HA3.
      destruct (GzWalkAS.asta_eq RT Σ' _ _ c3 HA3) as (ms3 & Hw & HA3e).
      destruct Hw as (a2' & a3' & m3 & -> & HC3 & MU3 & WM3 & MI3).
      destruct (goS_wA p q path Σ' st' m2 m3 j0 k8 k16 k24 k32 HI2 FR2 EN2 HQ2 HinL2 HAlo Hpq MU3 WM3 MI3)
        as (HI3 & FR3 & EN3 & _).
      exact (goS_free2 p q (zlen path + 1) Σ' st' m3 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 Hfc2 HI3 FR3 EN3 ltac:(lia) ltac:(lia) ltac:(lia)
               (pin_fdfs_only _ _ fdfs_only_true) (pin_mat_stable _ _ mat_stable_true) HA3e).
Qed.

(** From snprintf's entry (0x470e8 from 0x87718): snprintf(q, len + 1, "%s", path), then [goS_open]. *)
Lemma goS_snp : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (t0 t1 t2 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config) (F' : bvmap 5 word)
    (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> In (addr q, zlen path + 1) (rt_live RT Σ) ->
  0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  obsF mo0 (cfg_model cf) ->
  (forall cfo, obsF mo0 (cfg_model cfo) ->
     kb = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm))
                                                        O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat) ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB))
                              (wz (goA_s1 pm)) (wz (addr q)) (wz (zlen path + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7
                              (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) (wz (zlen path + 1))
                              (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6 F' fc'
                              GOA_SNP m)) cf ->
  implMAWk kb (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP t0 t1 t2 a4 a5 a6 a7 s11 t3 t4 t5 t6 PMc cf F' fc'
    HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HqL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms Ho KB HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CSnprintf) as HsS. pose proof (Hcstk CSnprintf) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  destruct LIT as (Hf0 & Hf1 & Hfacc).
  pose proof (af_acc_live RT AF Σ m _ _ HART HqL) as (_ & Hqacc).
  apply (goS_ret_unbind kb (zlen path) (fun _ => goM_open p q path pm)).
  replace GOA_SNP with (cpc_of CSnprintf) in HA by (rewrite Hcpc_sn; reflexivity).
  eapply (wk_callA0k RT nstep Hnobs).
  1: exact (Hsnp [] [(p, GZ_STATE_SIZE)] q (zlen path + 1) 0x21280 P fP kP path ltac:(lia) ltac:(lia) ltac:(lia)).
  17: exact HA.
  - intros mo tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - intros mo tr r mo' Hp. exact (tpath_ret_keep nstep _ mo tr r mo' Hp).
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [lia|].
    split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
    split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m P path SLK)| reflexivity].
  - cbn [zlen fmt_sA length Z.of_nat Pos.of_succ_nat].
    repeat apply Forall_cons; try apply Forall_nil; intros _.
    + split; [exact Hqacc| left; exists (addr q), (zlen path + 1); split; [exact HqL| lia]].
    + split; [exact (Hfacc Σ m HART)| right; right; right; change (zlen fmt_sA + 1) with 3; split; lia].
    + split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact Hfdo.
  - exact Hms.
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk') Ho1.
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RP) in HAe by (unfold GOA_RP; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    destruct HR as [-> HQ2].
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m m2 _ [] P 16 xw Hfr2 HPcl ltac:(lia) I). }
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    exact (goS_open path pm p q Σ' st' m2 mo0 kb j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPcl2 HPin HP1 HP2 HP8 HPL HQ2 HinL2 HA0 HA16 HAlo
             Hq0 Hq1 Hpq Hpm Hrej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ Ho Ho1) KB (asta_true RT Σ' _ _ cf' HAe)).
Qed.

(** From strlen's return (0x876dc): malloc(len + 1) (never NULL), the path field := q, snprintf's entry, then
    [goS_snp]. *)
Lemma goS_m2 : forall (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (m : mem) (mo0 : Model)
    (kb : nat) (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  obsF mo0 (cfg_model cf) ->
  (forall cfo, obsF mo0 (cfg_model cfo) ->
     kb = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm))
                                                        O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat) ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm))
                             (wz (zlen path)) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7
                             (wz SHB) (wz (goA_flags pm)) s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_RS) fc' None m (seg_rom bsegs))) cf ->
  implMAWk kb (goM_k path p pm) st goQ cf.
Proof.
  intros path pm p Σ st m mo0 kb j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HA0 HA16 HAlo AOFF Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms Ho KB HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CMalloc) as HsM. pose proof (Hcstk CMalloc) as HcM.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (EP : bv_unsigned (wz (addr p)) = addr p) by (apply unsigned_lit; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  pose proof (af_frames_range RT AF Σ m fP kP HART HPin') as (FP0 & FP1 & _).
  assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
  assert (HPhi : P + zlen path + 1 <= lo) by lia.
  (* malloc(len + 1)'s entry *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. apply goA_w5a. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
  unfold goM_k. cbv zeta. rewrite GBIND.
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply (wk_callAu0k RT nstep Hnobs).
  1: exact (Hmalloc [(p, GZ_STATE_SIZE)] (zlen path + 1) ltac:(lia) ltac:(cbn; lia)).
  18: exact HA1.
  - intros mo. exact (NB_MALLOC _ st mo).
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ st mo tr r mo' Hp).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_RM2)) with GOA_RM2 by (vm_compute; reflexivity). exact goS_site_m2.
    + left. rewrite E176. pose proof (goA3_s0 (addr p) ltac:(lia) ltac:(lia)) as Hs0. lia.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc _ Hfdo).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - rewrite (goS_mcost (zlen path + 1)) by lia. change (mcost 248) with (mcost 1) in Hcr.
    pose proof CRB0. pose proof Hcr2. lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & (bs & Hbl & Hbs) & Hsep).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RM2) in HAe by (unfold GOA_RM2; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ1 st st1
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    pose proof Henv2 as (_ & _ & Hl2 & _).
    assert (HqL : In (addr q, zlen path + 1) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ1))
      by (inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    pose proof (af_live_range RT AF Σ1 m2 (addr q) (zlen path + 1) HART2 HqL) as (_ & Hqe & _).
    assert (Hq1' : addr q + (zlen path + 1) <= lo) by (rewrite Esp1, Esp in Hqe; lia).
    assert (Hpq : addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q).
    { inversion Hsep as [|iv W Hiv _ E]. cbn [fst snd] in Hiv. unfold GZ_STATE_SIZE in Hiv. lia. }
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl16 : client c st1 (wz (usp + -176)) P 16) by exact (Hclframe c st st1 m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st1 m m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc bsegs m2 P (zlen path + 1))
      by exact (Hclacc c st st1 m m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia) (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st1 m m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (LOW2 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1, Esp; exact LOW0).
    (* the path field := q, to snprintf's entry *)
    eapply (wk_evt RT AF nstep Hnobs _ _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_w5b; try eassumption. lia. }
    intros c3 HA3.
    destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c3 HA3) as (ms3 & Hw & HA3e).
    destruct Hw as (m3 & -> & HC3 & MU3 & WM3 & MI3).
    pose proof (af_live_range RT AF Σ1 m2 (addr p) 248 HART2 HinL2) as (_ & _ & HAseg). unfold SEGTOP_A in HAseg.
    pose proof (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ1 st1 m2 m3
                  (addr p) 248 HI2 ltac:(cbn; right; left; reflexivity) HinL2 MU3 WM3 MI3 ltac:(lia) LOW2 ltac:(lia))
      as HI3.
    assert (FR3 : rw_cells bsegs m3 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
    { apply (rw_cells_transport bsegs _ m2 m3 _ _ FR2 MU3 WM3). cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (EN3 : errno_cellA m3).
    { apply (errno_munch m2 m3 _ EN2 MU3 WM3). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
    assert (SSP3 : exists g, ro_cells bsegs m3 D_iface.SSP_GUARD [C8 g]).
    { destruct SSP2 as (sg & Hsg). exists sg. apply (ro_cells_transport bsegs _ m2 m3 _ _ Hsg MU3).
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
    assert (HPc3 : cstr bsegs m3 P path).
    { destruct HPc2 as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_transport bsegs _ m2 m3 _ _ HPb MU3).
      rewrite goA_len. cbn [disjoint_from]. split; [| exact I].
      pose proof (FP1) as FP1'. pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin'))
        as (_ & _ & _ & FPL). pose proof (FPL (addr p) 248 HinL2). lia. }
    assert (HPa3 : acc bsegs m3 P (zlen path + 1)).
    { apply (goH_acc_tr _ m2 m3 _ _ HPa2 MU3). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (P + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (P + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (SLK3 : goS_slk m3 P path).
    { apply (goS_slk_munch _ m2 m3 P path SLK2 MU3 HP8 HPL). cbn [disjoint_from]. split; [| exact I].
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin')) as (_ & _ & _ & FPL).
      pose proof (FPL (addr p) 248 HinL2). lia. }
    exact (goS_snp path pm p q Σ1 st1 m3 mo0 kb j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) c3 F2
             fc2 HI3 FR3 HC3 EN3 SSP3 HPc3 HPa3 SLK3 HPcl16 HPin HP1 HP2 HP8 HPL HinL2 HqL HA0 HA16 HAlo Hq0 Hq1' Hpq
             Hpm Hrej Hlv0 ltac:(rewrite (goS_mcost (zlen path + 1)) in Ecr1 by lia; change (mcost 248) with (mcost 1)
                                   in Hcr; pose proof Hcr2; lia)
             ltac:(pose proof Hlv2; lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho Ho1) Ho2) Ho3) KB
             (asta_true RT Σ1 _ _ c3 HA3e)).
Qed.

(** strlen(path)'s call: the jal at 0x876d8 to the strlen trampoline (0x470a4). *)
Lemma goA_w4s : forall (ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                        : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m : mem),
  evt bsegs (eq (entry_st (wz GOA_RS) sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F1 fc1 0x47384 m))
    (MS (mkR ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F1 (wz GOA_STRLEN) fc1 None m (seg_rom bsegs)).
Proof. intros. unfold GOA_STRLEN, GOA_RS, entry_st. zstep. apply evt_done. reflexivity. Qed.



(** At strlen(path)'s call (0x876d8), what the rest of gz_open needs. *)
Definition goAt_sq (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (mo0 : Model) (cf1 : config) : Prop :=
  exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
         (j0 k8 k16 k24 k32 b0 b1 b2 b3 b4 b4b b5 : list byte) (PMc1 : Model -> Prop),
    ASTA RT Σ PMc1 (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm))
                                (wz P) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7
                                (wz SHB) (wz (goA_flags pm)) s10 s11 t3 t4 t5 t6)
                           F1 (wz GOA_STRLEN) fc1 None m1 (seg_rom bsegs))) cf1
    /\ fdfs_only PMc1 /\ mat_stable PMc1 /\ frm0 fc1 /\ obsF mo0 (cfg_model cf1)
    /\ goI [(p, GZ_STATE_SIZE)] Σ st m1
    /\ 0 < addr p /\ addr p mod 16 = 0 /\ addr p + 248 <= lo
    /\ (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p)
    /\ rw_cells bsegs m1 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)
    /\ rw_cells bsegs m1 (addr p) (goA_cells (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) b0 b1 b2 b3 b4 b4b b5)
    /\ errno_cellA m1 /\ (exists g, ro_cells bsegs m1 D_iface.SSP_GUARD [C8 g])
    /\ cstr bsegs m1 P path /\ acc bsegs m1 P (zlen path + 1) /\ goS_slk m1 P path /\ client c st (wz (usp + -176)) P 16
    /\ rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat.

(** The unwinder's chain across stores below its lowest frame record, and at a lower sp. *)
Lemma goS_uw_keep : forall ras (m m' : mem) f fp, uw_chain USTACK_TOP m f fp ras -> 0 <= f ->
  (forall a : word, f <= bv_unsigned a -> m' a = m a) -> uw_chain USTACK_TOP m' f fp ras.
Proof.
  induction ras as [|r ras IH]; intros m m' f fp H Hf Hag; cbn [uw_chain] in *; [exact H|].
  destruct H as (H1 & H2 & H3 & fp' & Hfp' & HC & HU). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  exists fp'. split; [exact Hfp'|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ HC). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply Hag. lia.
  - apply (IH m m' fp fp'); [exact HU| lia| intros a Ha; apply Hag; lia].
Qed.

Lemma goS_uw_lower : forall ras (m : mem) f f' fp, uw_chain USTACK_TOP m f fp ras -> f' <= f -> f < fp ->
  uw_chain USTACK_TOP m f' fp ras.
Proof.
  intros [|r ras] m f f' fp H Hf Hfp; cbn [uw_chain] in *.
  - unfold fp_stop in *. lia.
  - destruct H as (H1 & H2 & H3 & rest). split; [lia|]. split; [exact H2|]. split; [exact H3| exact rest].
Qed.


(** gzopen's entry through malloc(248) and the mode: the NULL return, or strlen's call handed to [REST]. *)
Lemma goS_head : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  (forall pm p Σ st cf1, parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
     goAt_sq path pm p Σ st (cfg_model cf) cf1 -> implMAWk (go_bits path mode cf) (goM_k path p pm) st goQ cf1) ->
  implMAWk (go_bits path mode cf) (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo EN0 SSP0
    CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA REST.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof ENV0 as (Henv0 & _ & Hlive0 & Hcl0 & Hcf0 & Hbd0).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI0.
  pose proof (af_sp0_win RT AF Σ0 m0 HART0) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW0; lia).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ0)) by exact (Hcf0 _ HPin).
  pose proof (af_frames_range RT AF Σ0 m0 fP kP HART0 HPin') as (FP0 & FP1 & _).
  pose proof (af_sp0_range RT AF Σ0 m0 HART0) as S0R. pose proof (goS_fs_pos kP) as FSP.
  assert (HPr : 0 < P < 2 ^ 63) by (unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  unfold gzopen, gz_open. rewrite GBIND.
  (* gzopen's entry to malloc(248)'s call *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ0 PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ0 PMc _ cf HA). }
  { intros ms <-. pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos0 & HMtop0).
    eapply goA_w0; try eassumption.
    all: try exact (af_client_consts RT AF Σ0 m0 HART0).
    all: unfold USTACK_TOP, zlen in *; lia. }
  intros ms1 c1 Hm0 HA1.
  destruct Hm0 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m1 & j0 & j8 & j16 & j24
                   & j32 & j40 & j48 & j56 & j64 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
  replace (usp - 176) with (usp + -176) in MU1 by lia.
  assert (HART1 : ART RT Σ0 m1).
  { apply (af_frame RT AF Σ0 m0 m1 (usp + -176) HART0); [unfold STACK_WIN in *; lia| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (goI_init addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP m1 ENV0 MU1 WM1 MI1
                HART1 ST1 ltac:(lia)) as HI1.
  (* malloc(248) *)
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply (wk_callAu0k RT nstep Hnobs).
  1: exact (Hmalloc [] GZ_STATE_SIZE ltac:(unfold GZ_STATE_SIZE; lia) ltac:(cbn; lia)).
  18: exact HA1.
  - intros mo. exact (NB_MALLOC _ s0st mo).
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ s0st mo tr r mo' Hp).
  - destruct CHAIN as (ras & Hin & Huw0). exists ras. split.
    + replace (bv_unsigned (wz GOA_M1)) with GOA_RA1 by (vm_compute; reflexivity). exact Hin.
    + rewrite E176. apply (goS_uw_lower ras m1 usp); [| lia | lia].
      apply (goS_uw_keep ras m0 m1 usp); [exact Huw0| lia|]. intros a Ha. apply MU1. cbn [outside].
      split; [lia| exact I].
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. pose proof (Hstk_c CMalloc). lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC0.
  - exact (pin_fdfs_only PMc _ Hfd).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART1.
  - split; [rewrite E176; exact ST1|]. split; [exact LOW0|]. split; [rewrite E176; unfold RT_STACK; lia|].
    split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176. lia.
  - lia.
  - pose proof CRB0. pose proof Hcr2. unfold GZ_STATE_SIZE. change (mcost 248) with 134217728.
    change (mcost 1) with 134217728 in *. lia.
  - pose proof LVB0. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (p & -> & -> & Hp0 & Hp1 & Hwr & (bs & Hbl & Hbs) & _).
    unfold GZ_STATE_SIZE in *.
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_M1) in HAe by (unfold GOA_M1; lia).
    cbn [app] in Henv2, Hlk1.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ0 Σ1 s0st st1
                  m1 m2 [] HI1 Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    set (A := addr p) in *.
    pose proof Henv2 as (Henv2' & _ & Hl2 & _).
    assert (HinL : In (A, 248) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    pose proof (Halign _ _ _ _ _ _ _ Henv2') as Hal. cbn [fp_of map fst] in Hal. inversion Hal as [|? ? HA16 _].
    cbn [fst] in HA16.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (HA0 & HAe' & _).
    assert (HAlo : A + 248 <= lo) by (rewrite Esp1 in HAe'; lia).
    pose proof (AOFF_ALL Σ1 m2 A 248 HART2 HinL) as AOFF.
    assert (FR2 : rw_cells bsegs m2 (usp + -176)
                    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64))
      by exact (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) (fun _ _ => I)).
    assert (HB2 : rw_cells bsegs m2 A [CB 248 bs]).
    { split; [split|].
      - cbn. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
      - cbn [cells_size csize Nat.add]. exact Hwr. }
    (* the mode string at malloc's return *)
    destruct HMc as [HMb HMr].
    pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos & HMtop).
    assert (HMh : Mo + zlen mode + 1 < 2 ^ 47).
    { pose proof RNGM as RNGM'.
      destruct RNGM' as [(p0 & k0 & Hp0' & H1 & H2) | [(f0 & k0 & Hf0 & H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
      - pose proof (af_live_range RT AF Σ0 m0 _ _ HART0 Hp0') as (_ & P1 & _).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - pose proof (af_frames_range RT AF Σ0 m0 _ _ HART0 Hf0) as (_ & P1 & _). pose proof (goS_fs_pos k0).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - unfold USTACK_TOP in *; lia.
      - unfold SEGTOP_A in *; lia. }
    assert (Hzm : 0 <= zlen mode) by (unfold zlen; lia).
    assert (HMb1 : bytes_at bsegs m1 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_transport bsegs _ m0 m1 _ _ HMb MU1). cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMb2 : bytes_at bsegs m2 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_agree bsegs m1 m2 _ _ HMb1). intros y Hy. eapply Labove; [exact Hfr2| rewrite E176; lia| exact I]. }
    assert (HMa1 : acc bsegs m1 Mo (zlen mode + 1)).
    { apply (goH_acc_tr _ m0 m1 _ _ ACCM MU1). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (Mo + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (Mo + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMa2 : acc bsegs m2 Mo (zlen mode + 1)).
    { pose proof (bs_stack_after RT AF Σ0 Σ1 m1 m2 (usp + -176) [(Mo, zlen mode + 1)] HART1 HART2 Esp1 Evsh1
                    ltac:(unfold STACK_WIN in *; lia) ltac:(constructor; [cbn; lia| constructor])
                    ltac:(constructor; [intros _; split; [exact HMa1| exact RNGM]| constructor])) as HBs.
      inversion HBs as [|? ? H1 _]. exact (proj1 (H1 ltac:(lia))). }
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1; exact LOW0).
    (* malloc's return through the mode to the free of the state or strlen's call *)
    eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_head; eassumption. }
    intros ms3 c3 Hhp HA3. cbv beta iota.
    (* the world after the head's stores into the frame and the state block *)
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr2. cbn [cells_size csize Nat.add goA_fr0] in Hsfr2.
    change (Z.of_nat 176) with 176 in Hsfr2. replace (usp + -176 + 176) with usp in Hsfr2 by lia.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (_ & _ & HAseg).
    assert (HPcl1 : client c s0st (wz (usp + -176)) P (zlen path + 1)).
    { pose proof HPc as [_ HPr2].
      apply (L_csub c s0st (wz (usp + -176)) P 16); [apply (Hclsp c s0st (wz usp)); [exact HPcl| rewrite E176, Eu; lia]
                                                    | lia| unfold zlen; lia| lia]. }
    assert (AFTER : forall m', munch [(usp - 176, usp); (A, A + 248)] m2 m' -> wmono bsegs m2 m' -> mem_inv bsegs m' ->
              goI [(p, GZ_STATE_SIZE)] Σ1 st1 m' /\ errno_cellA m'
              /\ (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g])
              /\ cstr bsegs m' P path /\ acc bsegs m' P (zlen path + 1) /\ goS_slk m' P path).
    { intros m' MU' WM' MI'.
      assert (HPhi : P + zlen path + 1 <= lo) by lia.
      assert (HPin1 : In (fP, kP) (rt_frames RT Σ1)) by (rewrite Efr1; exact HPin').
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 HPin1) as (_ & _ & _ & FPL).
      pose proof (FPL A 248 HinL) as FPA.
      assert (Hzp : 0 <= zlen path) by (unfold zlen; lia).
      assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
      assert (SH1 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp + -176, usp)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (SH2 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp - 176, usp); (A, A + 248)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
      destruct HPc as [HPb HPrc].
      assert (HPb1 : bytes_at bsegs m1 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_transport bsegs _ m0 m1 _ _ HPb MU1). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (HPb2 : bytes_at bsegs m2 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_agree bsegs m1 m2 _ _ HPb1). intros xw Hxw. rewrite goA_len in Hxw.
        exact (Hclkeep c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) xw Hfr2 HPcl1 Hxw I). }
      assert (HPa1 : acc bsegs m1 P (zlen path + 1)).
      { apply (goH_acc_tr _ m0 m1 _ _ ACCP MU1). intros i Hi. apply SH1. lia. }
      assert (HPa2 : acc bsegs m2 P (zlen path + 1))
        by exact (Hclacc c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia)
                     (fun _ _ => I) HPa1).
      split.
      { apply (goI_write2 addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP SPH
                 _ Σ1 st1 m2 m' A 248 [] HI2 Henv0); try assumption; [| lia| lia].
        cbn. left. reflexivity. }
      split.
      { destruct EN0 as [ev Hev].
        assert (Hev1 : rw_cells bsegs m1 (TP_A - 164) [C4 ev]).
        { apply (rw_cells_transport bsegs _ m0 m1 _ _ Hev MU1 WM1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold TP_A. split; [lia| exact I]. }
        destruct (goS_errno_frame _ _ _ _ _ Hfr2 (ex_intro _ ev Hev1)) as [ev2 Hev2]. exists ev2.
        apply (rw_cells_transport bsegs _ m2 m' _ _ Hev2 MU' WM'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold TP_A. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split.
      { destruct SSP0 as (sg & Hsg).
        assert (Hsg1 : ro_cells bsegs m1 D_iface.SSP_GUARD [C8 sg]).
        { apply (ro_cells_transport bsegs _ m0 m1 _ _ Hsg MU1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
        destruct (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) (ex_intro _ sg Hsg1)) as (sg2 & Hsg2). exists sg2.
        apply (ro_cells_transport bsegs _ m2 m' _ _ Hsg2 MU'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold D_iface.SSP_GUARD. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split; [split; [| exact HPrc]|].
      - apply (bytes_at_transport bsegs _ m2 m' _ _ HPb2 MU'). rewrite goA_len. cbn [disjoint_from].
        split; [lia|]. split; [lia| exact I].
      - split; [apply (goH_acc_tr _ m2 m' _ _ HPa2 MU'); intros i Hi; apply SH2; lia|].
        pose proof (goS_slk_of m0 P path SLK0) as SL0.
        pose proof (goS_slk_munch _ m0 m1 P path SL0 MU1 HP8 HPL ltac:(cbn [disjoint_from]; split; [lia| exact I]))
          as SL1.
        pose proof (goS_slk_frame s0st st1 m1 m2 (wz (usp + -176)) [] P path SL1 Hfr2
                      (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia))
                      (fun _ _ => I) HP8 HPL) as SL2.
        exact (goS_slk_munch _ m2 m' P path SL2 MU' HP8 HPL
                 ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])). }
    destruct Hhp as (j0' & Hhp). destruct (parse_mode mode mode0) as [pm|] eqn:Ep.
    + destruct (goA_rej pm) eqn:Erej; cbv iota in Hhp |- *.
      * (* a mode gz_open rejects: the free of the state, NULL *)
        replace (go_bits path mode cf) with 0%nat
          by (unfold go_bits, go_node; rewrite Ep; unfold goA_rej in Erej; rewrite Erej; reflexivity).
        unfold goA_rej in Erej. destruct (pm_mode pm =? GZ_NONE) eqn:E1; cbv iota.
        2: (destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)) eqn:E2; cbv iota;
            [| rewrite ?E1, ?E2 in Erej; cbn [orb] in Erej; rewrite Erej; cbv iota]).
        all: destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                              & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                              & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
        all: destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
        all: apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
                      s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
          [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
          | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
          | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
      * (* a mode gz_open opens with: strlen's call, handed to REST *)
        unfold goA_rej in Erej. apply orb_false_elim in Erej as [E1 E2].
        apply orb_false_elim in E1 as [E1a E1b].
        rewrite E1a, E1b, E2. cbv iota.
        refine (REST pm p Σ1 st1 c3 eq_refl ltac:(unfold goA_rej; rewrite E1a, E1b, E2; reflexivity) _).
        destruct Hhp as (ra & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s5' & s7' & s9' & s10' & t3' & t4'
                         & t5' & t6' & m3 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & FR3 & CL3 & ST3 & MU3 & WM3
                         & MI3).
        destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & SSP3 & HPc3 & HPa3 & SLK3).
        destruct (asta_unpin RT Σ0 PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
        destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
        exists ra, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', s5', s7', s9', s10', t3', t4', t5', t6', F2, fc2, m3,
          j0', k8, k16, k24, k32, b0, b1, b2, b3, b4, b4b, b5, (pin (fun _ => True) (cfg_model c2)).
        split; [exact HA3|].
        split; [exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))|].
        split; [exact (pin_mat_stable (fun _ => True) _ mat_stable_true)|].
        split; [exact Hfc2|].
        split; [exact (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho1 Ho2) Ho3)|].
        split; [exact HI3|].
        split; [exact HA0|]. split; [exact HA16|]. split; [exact HAlo|]. split; [exact AOFF|].
        split; [exact FR3|]. split; [exact CL3|]. split; [exact EN3|]. split; [exact SSP3|]. split; [exact HPc3|].
        split; [exact HPa3|]. split; [exact SLK3|].
        split; [exact (Hclframe c s0st st1 m1 m2 (wz (usp + -176)) [] P 16 Hfr2
                         (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia)))|].
        split; [first [exact Ecr1| lia]| exact Hlv1].
    + (* an unparsable mode: the free of the state, NULL *)
      replace (go_bits path mode cf) with 0%nat by (unfold go_bits, go_node; rewrite Ep; reflexivity).
      cbv iota.
      destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                       & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                       & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
      destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
      apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
               s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
        [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
        | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
        | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
Qed.

(** From strlen's call (0x876d8, [goAt_sq]): strlen(path) (its length back in a0), then [goS_m2]. *)
Lemma goS_rest : forall (path mode : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (cf0 cf1 : config)
    (fP : Z) (kP : nat),
  zlen path < 16 -> In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 ->
  parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
  goAt_sq path pm p Σ st (cfg_model cf0) cf1 ->
  implMAWk (go_bits path mode cf0) (goM_k path p pm) st goQ cf1.
Proof.
  intros path mode pm p Σ st cf0 cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s5 & s7 & s9 & s10 & t3 & t4 & t5 & t6 & F1 & fc1 & m1 &
     j0 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & PMc1 & HA & Hfdo & Hms & Hfc & Ho & HI & HA0 & HA16 & HAlo & AOFF
     & FR & HCc & EN & SSP & HPc & HPa & SLK & HPcl & Hcr & Hlv).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  pose proof (Hstk_c CStrlen) as HsS. pose proof (Hcstk CStrlen) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  assert (HinL : In (addr p, 248) (rt_live RT Σ)) by (inversion Hl; assumption).
  destruct (goK_cells_full m1 (addr p) _ _ _ _ _ _ _ _ _ _ _ HCc) as [J HC].
  (* the word's bit is the open's, read at any config the model agrees with *)
  assert (KB : forall cfo, obsF (cfg_model cf0) (cfg_model cfo) ->
             go_bits path mode cf0
             = (if fs_refusable (open_node (bytes_of path) (Z.lor (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm))
                                                              O_LARGEFILE)) (cfg_model cfo) then 1 else 0)%nat).
  { intros cfo Hob. unfold go_bits, go_node. rewrite Ep. unfold goA_rej in Erej. rewrite Erej.
    rewrite (ImplMAW.fs_refusable_obs obsF wk_obsF_fdfs _ _ _ Hob). reflexivity. }
  assert (Hpm : goA_pm_ok pm)
    by exact (goA_parse_ok mode mode0 pm Ep ltac:(split; [left; reflexivity| left; reflexivity])).
  assert (Hlv0 : goS_lvl_ok pm) by exact (goS_lvl_parse mode mode0 pm Ep goS_lvl_mode0).
  (* the jal to strlen *)
  eapply (wk_evt_eq RT AF nstep Hnobs _ _ _ _ Σ PMc1 (cfg_model cf1)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc1 _ cf1 HA). }
  { intros ms <-. apply goA_w4s. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc1 (cfg_model cf1) _ c1 HA1) as [_ Ho1].
  apply (goS_ret_unbind _ (zlen path) (fun _ => goM_k path p pm)).
  replace 0x47384 with (cpc_of CStrlen) in HA1 by (rewrite Hcpc_s; reflexivity).
  eapply (wk_callA0k RT nstep Hnobs).
  1: exact (goS_cc_retv _ _ _ _ _ _ _ _ _ _ _ _ _ (Hstrlen [(p, GZ_STATE_SIZE)] P fP kP path ltac:(lia))).
  17: exact HA1.
  - intros mo tr r mo' Hp w. cbn in Hp |- *. destruct Hp as (E1 & E2 & E3). repeat split; assumption.
  - intros mo tr r mo' Hp. exact (tpath_ret_keep nstep _ mo tr r mo' Hp).
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m1 P path SLK)| reflexivity].
  - apply Forall_cons; [| apply Forall_nil]. intros _.
    split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc1 _ Hfdo).
  - exact (pin_mat_stable PMc1 _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - change (mcost 248) with (mcost 1) in Hcr. pose proof CRB0. pose proof Hcr2.
    assert (0 <= mcost 1) by (unfold mcost; cbn; lia). lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk') Ho2.
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (-> & ->).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RS) in HAe by (unfold GOA_RS; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m1 m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m1 m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m1 m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m1 m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc bsegs m2 P (zlen path + 1))
      by exact (Hclacc c st st' m1 m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin
                 ltac:(pose proof (af_frames_range RT AF Σ m1 fP kP HART HPin') as (? & _); lia) HP1 ltac:(lia)
                 (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st' m1 m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2; assumption).
    exact (goS_m2 path pm p Σ' st' m2 (cfg_model cf0) (go_bits path mode cf0) j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPa2 SLK2 HPcl2 HPin HP1 HP2 HP8 HPL
             HinL2 HA0 HA16 HAlo AOFF Hpm Erej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho Ho1) Ho2) KB (asta_true RT Σ' _ _ cf' HAe)).
Qed.

(** gzopen from its entry: [goS_head], its rest by [goS_rest]. *)
Lemma goS_main : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  implMAWk (go_bits path mode cf) (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo
    EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA.
  apply (goS_head path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0
           HMc HMo EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA).
  intros pm p Σ st cf1 Ep Erej Hsq. exact (goS_rest path mode pm p Σ st cf cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej Hsq).
Qed.


(** A word-form piece is an implMA piece (the 0-bit stretches after the open). *)
Lemma goS_toA : forall k {X} (act : @M St X) s Q cf, implMAWk k act s Q cf -> implMA bsegs node nstep obsF act s Q cf.
Proof.
  intros k X act s Q cf H. apply goS_implMA_of_implMAW.
  exact (ImplMAW.implMAWk_implMAW bsegs nstep obsF k act s Q cf H).
Qed.

Lemma goF_evt_eq : forall {X} (act : @M St X) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) cc,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm cc -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall ms' c', Pm' ms' -> ASTA RT Σ (pin PMc mo0) (eq ms') c' -> implMA bsegs node nstep obsF act s Q c') ->
  implMA bsegs node nstep obsF act s Q cc.
Proof.
  intros X act s Q Σ PMc mo0 Pm Pm' cc HM HA Hw Hk.
  apply (implMA_evt RT AF nstep Hnobs act s Q Σ PMc mo0 Pm Pm' cc HM HA Hw).
  intros c' H. destruct H as (H1 & H2 & H3 & H4).
  apply (Hk _ c' H2). split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

Lemma goF_ret_unbind : forall {X Y} (a : X) (f : X -> @M St Y) s Q cf,
  implMA bsegs node nstep obsF (mbind (mret a) f) s Q cf -> implMA bsegs node nstep obsF (f a) s Q cf.
Proof. intros X Y a f s Q cf H. exact H. Qed.

(** A runtime callee by its [call_contract_Au] whose model paths keep the model, then the rest (implMA). *)
Lemma goF_callAu0k : forall {X Y : Type} (act : @M St X) (k : X -> @M St Y) s Q pc stk fk cr lv O Xs K O' pre Bs R
    (ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F1 : bvmap 5 word) (fc1 : bv 32) (m : mem) (c1 : Cl) (lo1 : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act Xs K O' pre Bs R ->
  (forall mo tr r mo', tpath nstep (act s) mo tr r mo' -> obsF mo mo') ->
  unwind_ch m ra s0 sp ->
  env_A Σ c1 s m O sp tp' lo1 ->
  pre c1 s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c1 s m sp) ->
  lo1 <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc1 ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo1 -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F1 fc1 pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp' tp' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       c1 s m lo1 Xs K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo1 m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     obsF (cfg_model cf) (cfg_model cf') -> implMA bsegs node nstep obsF (k r) s' Q cf') ->
  implMA bsegs node nstep obsF (mbind act k) s Q cf.
Proof.
  intros X Y act k s Q pc stk fk cr lv O Xs K O' pre Bs R ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m c1 lo1 Σ PMc cf HC KP Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall
    Hceil Hfk Hcr Hlv HA Hk.
  eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs
             | (apply implMA_keep;
                [ exact (HC ra sp gp' tp' t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                           t5 t6 F1 fc1 m c1 s lo1 Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
                           Hlv HA)
                | intros tr r mo' Hp'; exact (KP _ _ _ _ Hp')])
             | (intros r s' c' (H1 & H2); exact (Hk r s' c' H1 H2)) ].
Qed.

Lemma goF_open : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  u8arr bsegs m (addr q) (gz_bytes (path ++ [0])) ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm)) a0 a1
                             a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) s7
                             (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                        F' (wz GOA_RP) fc' None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s10 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPcl HPin HP1 HP2 HP8 HPL HQ HinL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv Hfc
    Hfdo Hms HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c COpen) as HsO. pose proof (Hcstk COpen) as HcO.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (HXe : forall x, usp + -176 <= x < usp -> outside ERRNO_IV x)
    by (intros x Hx; cbn [outside ERRNO_IV]; unfold TP_A; split; [lia| exact I]).
  destruct Hpm as [Hmd0 Hdr0]. unfold goA_rej in Hrej. apply orb_false_elim in Hrej as [Er1 Er2].
  assert (Hmd : pm_mode pm = GZ_READ \/ pm_mode pm = GZ_WRITE \/ pm_mode pm = GZ_APPEND).
  { destruct Hmd0 as [E|E]; [rewrite E in Er1; discriminate| exact E]. }
  (* the flags, to open's entry *)
  eapply (goF_evt_eq _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. eapply (goA_w5c RT AF lo usp P (addr p)); try eassumption.
    - split; [exact Hmd0| exact Hdr0].
    - unfold goA_rej. rewrite Er1, Er2. reflexivity. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  unfold goM_open. replace (-1 >? -1) with false by reflexivity. cbv iota. rewrite GBIND.
  replace GOA_OPEN with (cpc_of COpen) in HA1 by (rewrite Hcpc_o; reflexivity).
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  1: exact (HopenF [(q, zlen path + 1); (p, GZ_STATE_SIZE)] P path (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm) fP kP
              Hmd HPL).
  15: exact HA1.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HPc|].
    split; [exact HPcl|]. split; [exact HPin|]. split; [exact HP1|]. split; [exact HP2|]. split; [exact HP8|].
    split; [exact EN| exact SSP].
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc _ Hfdo).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RO) in HAe by (unfold GOA_RO; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 ERRNO_IV HI Henv2 Hfr2 (fun x H => H) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) HXe) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; right; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    assert (HQ2 : u8arr bsegs m2 (addr q) (gz_bytes (path ++ [0]))).
    { apply (u8arr_agree bsegs m m2 _ _ HQ). rewrite goA_len.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| lia]. }
    destruct HR as [Hr EN2].
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    assert (LOW2 : rt_sp0 RT Σ' - STACK_WIN <= lo) by (rewrite Esp', Esp; exact LOW0).
    pose proof HART2 as HART2'.
    destruct r as [fd|e]; cbv iota.
    + (* open gave fd *)
      destruct Hr as [-> Hfd].
      assert (Hdir : goA_dir pm = -1 \/ goA_dir pm = 0 \/ goA_dir pm = 1).
      { unfold goA_dir. destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 0)); [right; right; reflexivity|].
        destruct Hdr0 as [E|[E|E]]; rewrite E; auto. }
      assert (Hrdd : pm_mode pm = GZ_READ -> goA_dir pm = 1 \/ goA_dir pm = -1).
      { intros E. unfold goA_dir. rewrite E, Z.eqb_refl. cbn [andb].
        destruct Hdr0 as [D|[D|D]]; rewrite D; cbn [Z.eqb Pos.eqb]; [left; reflexivity| | right; reflexivity].
        rewrite E, D in Er1. cbn in Er1. discriminate Er1. }
      destruct Hlv0 as [Hlvl Hstrat].
      apply (goS_toA 0).
      exact (goS_ok p q path (pm_mode pm) fd (goA_dir pm) (pm_level pm) (pm_strategy pm) Σ' st' m2 j0 k8 k16 k24 k32 J
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 EN2 HQ2 HC2 HinL2 HA0 HA16
               HAlo Hq0 Hq1 Hpq Hfd Hmd Hdir Hrdd Hlvl Hstrat (proj2 HPc) HPL ltac:(lia) ltac:(lia) Hfc2
               fdfs_only_true mat_stable_true (asta_true RT Σ' _ _ cf' HAe)).
    + (* open failed: free(q), free(state), NULL *)
      subst h0.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf')).
      { exact mat_stable_true. }
      { exact (asta_pin RT Σ' _ _ cf' HAe). }
      { intros ms <-. eapply goA_w6f; eassumption. }
      intros c3 HA3.
      destruct (GzWalkAS.asta_eq RT Σ' _ _ c3 HA3) as (ms3 & Hw & HA3e).
      destruct Hw as (a2' & a3' & m3 & -> & HC3 & MU3 & WM3 & MI3).
      destruct (goS_wA p q path Σ' st' m2 m3 j0 k8 k16 k24 k32 HI2 FR2 EN2 HQ2 HinL2 HAlo Hpq MU3 WM3 MI3)
        as (HI3 & FR3 & EN3 & _).
      apply (goS_toA 0).
      exact (goS_free2 p q (zlen path + 1) Σ' st' m3 j0 k8 k16 k24 k32 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (pin (fun _ => True) (cfg_model cf')) c3 F2 fc2 Hfc2 HI3 FR3 EN3 ltac:(lia) ltac:(lia) ltac:(lia)
               (pin_fdfs_only _ _ fdfs_only_true) (pin_mat_stable _ _ mat_stable_true) HA3e).
Qed.

Lemma goF_snp : forall (path : list Z) (pm : gzmode) (p q : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (t0 t1 t2 a4 a5 a6 a7 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config) (F' : bvmap 5 word)
    (fc' : bv 32),
  goI [(q, zlen path + 1); (p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p)
    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q)))) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> In (addr q, zlen path + 1) (rt_live RT Σ) ->
  0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  0 < addr q -> addr q + (zlen path + 1) <= lo -> (addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - cr_of FGzopen <= rt_credit RT Σ ->
  (length (rt_live RT Σ) <= length (rt_live RT Σ0) + lv_of FGzopen)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB))
                              (wz (goA_s1 pm)) (wz (addr q)) (wz (zlen path + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7
                              (wz (addr p + 24)) (wz (-1)) (wz P) (wz (addr p)) (wz (addr p + 32)) (wz (zlen path + 1))
                              (wz SHB) (wz (goA_flags pm)) (wz ((addr p + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6 F' fc'
                              GOA_SNP m)) cf ->
  implMA bsegs node nstep obsF (goM_open p q path pm) st goQ cf.
Proof.
  intros path pm p q Σ st m j0 k8 k16 k24 k32 J fP kP t0 t1 t2 a4 a5 a6 a7 s10 t3 t4 t5 t6 PMc cf F' fc'
    HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HqL HA0 HA16 HAlo Hq0 Hq1 Hpq Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms HA.
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CSnprintf) as HsS. pose proof (Hcstk CSnprintf) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  destruct LIT as (Hf0 & Hf1 & Hfacc).
  pose proof (af_acc_live RT AF Σ m _ _ HART HqL) as (_ & Hqacc).
  apply (goF_ret_unbind (zlen path) (fun _ => goM_open p q path pm)).
  replace GOA_SNP with (cpc_of CSnprintf) in HA by (rewrite Hcpc_sn; reflexivity).
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  1: exact (Hsnp [] [(p, GZ_STATE_SIZE)] q (zlen path + 1) 0x21280 P fP kP path ltac:(lia) ltac:(lia) ltac:(lia)).
  15: exact HA.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [lia|].
    split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
    split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m P path SLK)| reflexivity].
  - cbn [zlen fmt_sA length Z.of_nat Pos.of_succ_nat].
    repeat apply Forall_cons; try apply Forall_nil; intros _.
    + split; [exact Hqacc| left; exists (addr q), (zlen path + 1); split; [exact HqL| lia]].
    + split; [exact (Hfacc Σ m HART)| right; right; right; change (zlen fmt_sA + 1) with 3; split; lia].
    + split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact Hfdo.
  - exact Hms.
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - pose proof CRB0. lia.
  - pose proof LVB0. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RP) in HAe by (unfold GOA_RP; lia).
    cbn [app] in Henv2, Hlk'.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p)
                    (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) (goA_set32 J (wz (addr q))))).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm)
                                      (goA_set32 J (wz (addr q)))))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    destruct HR as [-> HQ2].
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m m2 _ [] P 16 xw Hfr2 HPcl ltac:(lia) I). }
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    exact (goF_open path pm p q Σ' st' m2 j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPcl2 HPin HP1 HP2 HP8 HPL HQ2 HinL2 HA0 HA16 HAlo
             Hq0 Hq1 Hpq Hpm Hrej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (asta_true RT Σ' _ _ cf' HAe)).
Qed.

Lemma goF_m2 : forall (path : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (m : mem)
    (j0 k8 k16 k24 k32 : list byte) (J : goA_junk) (fP : Z) (kP : nat)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config)
    (F' : bvmap 5 word) (fc' : bv 32),
  goI [(p, GZ_STATE_SIZE)] Σ st m ->
  rw_cells bsegs m (usp + -176) (frA (addr p) j0 k8 k16 k24 k32) ->
  rw_cells bsegs m (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J) ->
  errno_cellA m -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  cstr bsegs m P path -> acc bsegs m P (zlen path + 1) -> goS_slk m P path -> client c st (wz (usp + -176)) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> zlen path < 16 ->
  In (addr p, 248) (rt_live RT Σ) -> 0 < addr p -> addr p mod 16 = 0 -> addr p + 248 <= lo ->
  (addr p + 248 <= 0x7fff8000 \/ 0x10007fff8007 <= addr p) ->
  goA_pm_ok pm -> goA_rej pm = false -> goS_lvl_ok pm ->
  rt_credit RT Σ0 - mcost 248 <= rt_credit RT Σ -> (length (rt_live RT Σ) <= length (rt_live RT Σ0) + 1)%nat ->
  frm0 fc' -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((addr p + 24) ≫ 3 + SHB)) (wz (goA_s1 pm))
                             (wz (zlen path)) a1 a2 a3 a4 a5 a6 a7 (wz (addr p + 24)) (wz (-1)) (wz P) s5 (wz (addr p)) s7
                             (wz SHB) (wz (goA_flags pm)) s10 s11 t3 t4 t5 t6)
                        F' (wz GOA_RS) fc' None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (goM_k path p pm) st goQ cf.
Proof.
  intros path pm p Σ st m j0 k8 k16 k24 k32 J fP kP ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 t3 t4 t5 t6 PMc
    cf F' fc' HI FR HC EN SSP HPc HPa SLK HPcl HPin HP1 HP2 HP8 HPL HinL HA0 HA16 HAlo AOFF Hpm Hrej Hlv0 Hcr Hlv
    Hfc Hfdo Hms HA.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (LOW : rt_sp0 RT Σ - STACK_WIN <= lo) by (rewrite Esp; exact LOW0).
  pose proof (af_sp0_win RT AF Σ m HART) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  pose proof (Hstk_c CMalloc) as HsM. pose proof (Hcstk CMalloc) as HcM.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (EP : bv_unsigned (wz (addr p)) = addr p) by (apply unsigned_lit; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  pose proof (af_frames_range RT AF Σ m fP kP HART HPin') as (FP0 & FP1 & _).
  assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
  assert (HPhi : P + zlen path + 1 <= lo) by lia.
  (* malloc(len + 1)'s entry *)
  eapply (goF_evt_eq _ _ _ Σ PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc _ cf HA). }
  { intros ms <-. apply goA_w5a. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
  unfold goM_k. cbv zeta. rewrite GBIND.
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply goF_callAu0k.
  1: exact (Hmalloc [(p, GZ_STATE_SIZE)] (zlen path + 1) ltac:(lia) ltac:(cbn; lia)).
  17: exact HA1.
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ st mo tr r mo' Hp).
  - apply unwind_ok_ch. split.
    + replace (bv_unsigned (wz GOA_RM2)) with GOA_RM2 by (vm_compute; reflexivity). exact goS_site_m2.
    + left. rewrite E176. pose proof (goA3_s0 (addr p) ltac:(lia) ltac:(lia)) as Hs0. lia.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc _ Hfdo).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - rewrite (goS_mcost (zlen path + 1)) by lia. change (mcost 248) with (mcost 1) in Hcr.
    pose proof CRB0. pose proof Hcr2. lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (q & -> & -> & Hq0 & Hq1 & Hwr & (bs & Hbl & Hbs) & Hsep).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RM2) in HAe by (unfold GOA_RM2; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ1 st st1
                  m m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    pose proof Henv2 as (_ & _ & Hl2 & _).
    assert (HqL : In (addr q, zlen path + 1) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ1))
      by (inversion Hl2 as [|? ? _ Hl2']; inversion Hl2'; assumption).
    pose proof (af_live_range RT AF Σ1 m2 (addr q) (zlen path + 1) HART2 HqL) as (_ & Hqe & _).
    assert (Hq1' : addr q + (zlen path + 1) <= lo) by (rewrite Esp1, Esp in Hqe; lia).
    assert (Hpq : addr q + (zlen path + 1) <= addr p \/ addr p + 248 <= addr q).
    { inversion Hsep as [|iv W Hiv _ E]. cbn [fst snd] in Hiv. unfold GZ_STATE_SIZE in Hiv. lia. }
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree bsegs m m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl16 : client c st1 (wz (usp + -176)) P 16) by exact (Hclframe c st st1 m m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st1 m m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc bsegs m2 P (zlen path + 1))
      by exact (Hclacc c st st1 m m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia) (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st1 m m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (LOW2 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1, Esp; exact LOW0).
    (* the path field := q, to snprintf's entry *)
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_w5b; try eassumption. lia. }
    intros c3 HA3.
    destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c3 HA3) as (ms3 & Hw & HA3e).
    destruct Hw as (m3 & -> & HC3 & MU3 & WM3 & MI3).
    pose proof (af_live_range RT AF Σ1 m2 (addr p) 248 HART2 HinL2) as (_ & _ & HAseg). unfold SEGTOP_A in HAseg.
    pose proof (goI_write addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP _ Σ1 st1 m2 m3
                  (addr p) 248 HI2 ltac:(cbn; right; left; reflexivity) HinL2 MU3 WM3 MI3 ltac:(lia) LOW2 ltac:(lia))
      as HI3.
    assert (FR3 : rw_cells bsegs m3 (usp + -176) (frA (addr p) j0 k8 k16 k24 k32)).
    { apply (rw_cells_transport bsegs _ m2 m3 _ _ FR2 MU3 WM3). cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (EN3 : errno_cellA m3).
    { apply (errno_munch m2 m3 _ EN2 MU3 WM3). cbn [disjoint_from]. unfold TP_A. split; [lia| exact I]. }
    assert (SSP3 : exists g, ro_cells bsegs m3 D_iface.SSP_GUARD [C8 g]).
    { destruct SSP2 as (sg & Hsg). exists sg. apply (ro_cells_transport bsegs _ m2 m3 _ _ Hsg MU3).
      cbn [disjoint_from cells_size csize Nat.add Z.of_nat]. unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
    assert (HPc3 : cstr bsegs m3 P path).
    { destruct HPc2 as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_transport bsegs _ m2 m3 _ _ HPb MU3).
      rewrite goA_len. cbn [disjoint_from]. split; [| exact I].
      pose proof (FP1) as FP1'. pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin'))
        as (_ & _ & _ & FPL). pose proof (FPL (addr p) 248 HinL2). lia. }
    assert (HPa3 : acc bsegs m3 P (zlen path + 1)).
    { apply (goH_acc_tr _ m2 m3 _ _ HPa2 MU3). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (P + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (P + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (SLK3 : goS_slk m3 P path).
    { apply (goS_slk_munch _ m2 m3 P path SLK2 MU3 HP8 HPL). cbn [disjoint_from]. split; [| exact I].
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 ltac:(rewrite Efr1; exact HPin')) as (_ & _ & _ & FPL).
      pose proof (FPL (addr p) 248 HinL2). lia. }
    exact (goF_snp path pm p q Σ1 st1 m3 j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) c3 F2
             fc2 HI3 FR3 HC3 EN3 SSP3 HPc3 HPa3 SLK3 HPcl16 HPin HP1 HP2 HP8 HPL HinL2 HqL HA0 HA16 HAlo Hq0 Hq1' Hpq
             Hpm Hrej Hlv0 ltac:(rewrite (goS_mcost (zlen path + 1)) in Ecr1 by lia; change (mcost 248) with (mcost 1)
                                   in Hcr; pose proof Hcr2; lia)
             ltac:(pose proof Hlv2; lia) Hfc2 fdfs_only_true mat_stable_true
             (asta_true RT Σ1 _ _ c3 HA3e)).
Qed.

Lemma goF_head : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  (forall pm p Σ st cf1, parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
     goAt_sq path pm p Σ st (cfg_model cf) cf1 -> implMA bsegs node nstep obsF (goM_k path p pm) st goQ cf1) ->
  implMA bsegs node nstep obsF (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo EN0 SSP0
    CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA REST.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof ENV0 as (Henv0 & _ & Hlive0 & Hcl0 & Hcf0 & Hbd0).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI0.
  pose proof (af_sp0_win RT AF Σ0 m0 HART0) as W0.
  assert (LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW0; lia).
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ0)) by exact (Hcf0 _ HPin).
  pose proof (af_frames_range RT AF Σ0 m0 fP kP HART0 HPin') as (FP0 & FP1 & _).
  pose proof (af_sp0_range RT AF Σ0 m0 HART0) as S0R. pose proof (goS_fs_pos kP) as FSP.
  assert (HPr : 0 < P < 2 ^ 63) by (unfold STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  unfold gzopen, gz_open. rewrite GBIND.
  (* gzopen's entry to malloc(248)'s call *)
  eapply (goF_evt_eq _ _ _ Σ0 PMc (cfg_model cf)).
  { exact Hms. }
  { exact (asta_pin RT Σ0 PMc _ cf HA). }
  { intros ms <-. pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos0 & HMtop0).
    eapply goA_w0; try eassumption.
    all: try exact (af_client_consts RT AF Σ0 m0 HART0).
    all: unfold USTACK_TOP, zlen in *; lia. }
  intros ms1 c1 Hm0 HA1.
  destruct Hm0 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m1 & j0 & j8 & j16 & j24
                   & j32 & j40 & j48 & j56 & j64 & -> & FR1 & ST1 & MU1 & WM1 & MI1).
  replace (usp - 176) with (usp + -176) in MU1 by lia.
  assert (HART1 : ART RT Σ0 m1).
  { apply (af_frame RT AF Σ0 m0 m1 (usp + -176) HART0); [unfold STACK_WIN in *; lia| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (goI_init addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP m1 ENV0 MU1 WM1 MI1
                HART1 ST1 ltac:(lia)) as HI1.
  (* malloc(248) *)
  replace GOA_MALLOC with (cpc_of CMalloc) in HA1 by (rewrite Hcpc_m; reflexivity).
  eapply goF_callAu0k.
  1: exact (Hmalloc [] GZ_STATE_SIZE ltac:(unfold GZ_STATE_SIZE; lia) ltac:(cbn; lia)).
  17: exact HA1.
  - intros mo tr r mo' Hp. exact (KEEP_MALLOC _ s0st mo tr r mo' Hp).
  - destruct CHAIN as (ras & Hin & Huw0). exists ras. split.
    + replace (bv_unsigned (wz GOA_M1)) with GOA_RA1 by (vm_compute; reflexivity). exact Hin.
    + rewrite E176. apply (goS_uw_lower ras m1 usp); [| lia | lia].
      apply (goS_uw_keep ras m0 m1 usp); [exact Huw0| lia|]. intros a Ha. apply MU1. cbn [outside].
      split; [lia| exact I].
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI1 HTP).
  - reflexivity.
  - constructor.
  - rewrite E176. pose proof (Hstk_c CMalloc). lia.
  - rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - exact FC0.
  - exact (pin_fdfs_only PMc _ Hfd).
  - exact (pin_mat_stable PMc _ Hms).
  - exact HART1.
  - split; [rewrite E176; exact ST1|]. split; [exact LOW0|]. split; [rewrite E176; unfold RT_STACK; lia|].
    split; [rewrite E176; lia|].
    rewrite E176. replace (usp + -176) with (usp + (-11) * 16) by lia. rewrite Z.mod_add by lia. exact U16.
  - rewrite E176. lia.
  - lia.
  - pose proof CRB0. pose proof Hcr2. unfold GZ_STATE_SIZE. change (mcost 248) with 134217728.
    change (mcost 1) with 134217728 in *. lia.
  - pose proof LVB0. lia.
  - intros r st1 c2 (Σ1 & HA2 & Efr1 & Ecr1 & Esp1 & Evsh1 & Hlv1 & Hlk1) Ho2.
    destruct (GzWalkAS.asta_eq RT Σ1 _ _ c2 HA2) as (ms2 & (Hpost & Haft) & HAe). clear HA2.
    destruct Hpost as (v0 & v1 & v2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (p & -> & -> & Hp0 & Hp1 & Hwr & (bs & Hbl & Hbs) & _).
    unfold GZ_STATE_SIZE in *.
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_M1) in HAe by (unfold GOA_M1; lia).
    cbn [app] in Henv2, Hlk1.
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ0 Σ1 s0st st1
                  m1 m2 [] HI1 Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr1 Esp1 Evsh1 Hlk1) as HI2.
    set (A := addr p) in *.
    pose proof Henv2 as (Henv2' & _ & Hl2 & _).
    assert (HinL : In (A, 248) (rt_live RT Σ1)) by (inversion Hl2; assumption).
    pose proof (Halign _ _ _ _ _ _ _ Henv2') as Hal. cbn [fp_of map fst] in Hal. inversion Hal as [|? ? HA16 _].
    cbn [fst] in HA16.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (HA0 & HAe' & _).
    assert (HAlo : A + 248 <= lo) by (rewrite Esp1 in HAe'; lia).
    pose proof (AOFF_ALL Σ1 m2 A 248 HART2 HinL) as AOFF.
    assert (FR2 : rw_cells bsegs m2 (usp + -176)
                    (goA_fr0 cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 j0 j8 j16 j24 j32 j40 j48 j56 j64))
      by exact (goS_fr_carry _ _ _ _ _ _ Hfr2 FR1 ltac:(cbn; lia) (fun _ _ => I)).
    assert (HB2 : rw_cells bsegs m2 A [CB 248 bs]).
    { split; [split|].
      - cbn. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
      - cbn [cells_size csize Nat.add]. exact Hwr. }
    (* the mode string at malloc's return *)
    destruct HMc as [HMb HMr].
    pose proof (rng_top RT AF Σ0 m0 Mo _ HART0 RNGM) as (HMpos & HMtop).
    assert (HMh : Mo + zlen mode + 1 < 2 ^ 47).
    { pose proof RNGM as RNGM'.
      destruct RNGM' as [(p0 & k0 & Hp0' & H1 & H2) | [(f0 & k0 & Hf0 & H1 & H2) | [(H1 & H2) | (H1 & H2)]]].
      - pose proof (af_live_range RT AF Σ0 m0 _ _ HART0 Hp0') as (_ & P1 & _).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - pose proof (af_frames_range RT AF Σ0 m0 _ _ HART0 Hf0) as (_ & P1 & _). pose proof (goS_fs_pos k0).
        unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *; lia.
      - unfold USTACK_TOP in *; lia.
      - unfold SEGTOP_A in *; lia. }
    assert (Hzm : 0 <= zlen mode) by (unfold zlen; lia).
    assert (HMb1 : bytes_at bsegs m1 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_transport bsegs _ m0 m1 _ _ HMb MU1). cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMb2 : bytes_at bsegs m2 Mo (gz_bytes (mode ++ [0]))).
    { apply (bytes_at_agree bsegs m1 m2 _ _ HMb1). intros y Hy. eapply Labove; [exact Hfr2| rewrite E176; lia| exact I]. }
    assert (HMa1 : acc bsegs m1 Mo (zlen mode + 1)).
    { apply (goH_acc_tr _ m0 m1 _ _ ACCM MU1). intros i Hi. unfold shad, SHB.
      pose proof (Z.div_le_mono (Mo + i) (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_pos (Mo + i) 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HMa2 : acc bsegs m2 Mo (zlen mode + 1)).
    { pose proof (bs_stack_after RT AF Σ0 Σ1 m1 m2 (usp + -176) [(Mo, zlen mode + 1)] HART1 HART2 Esp1 Evsh1
                    ltac:(unfold STACK_WIN in *; lia) ltac:(constructor; [cbn; lia| constructor])
                    ltac:(constructor; [intros _; split; [exact HMa1| exact RNGM]| constructor])) as HBs.
      inversion HBs as [|? ? H1 _]. exact (proj1 (H1 ltac:(lia))). }
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp1; exact LOW0).
    (* malloc's return through the mode to the free of the state or strlen's call *)
    eapply (goF_evt_eq _ _ _ Σ1 (fun _ => True) (cfg_model c2)).
    { exact mat_stable_true. }
    { exact (asta_pin RT Σ1 _ _ c2 HAe). }
    { intros ms <-. eapply goA_head; eassumption. }
    intros ms3 c3 Hhp HA3. cbv beta iota.
    (* the world after the head's stores into the frame and the state block *)
    pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr2. cbn [cells_size csize Nat.add goA_fr0] in Hsfr2.
    change (Z.of_nat 176) with 176 in Hsfr2. replace (usp + -176 + 176) with usp in Hsfr2 by lia.
    pose proof (af_live_range RT AF Σ1 m2 A 248 HART2 HinL) as (_ & _ & HAseg).
    assert (HPcl1 : client c s0st (wz (usp + -176)) P (zlen path + 1)).
    { pose proof HPc as [_ HPr2].
      apply (L_csub c s0st (wz (usp + -176)) P 16); [apply (Hclsp c s0st (wz usp)); [exact HPcl| rewrite E176, Eu; lia]
                                                    | lia| unfold zlen; lia| lia]. }
    assert (AFTER : forall m', munch [(usp - 176, usp); (A, A + 248)] m2 m' -> wmono bsegs m2 m' -> mem_inv bsegs m' ->
              goI [(p, GZ_STATE_SIZE)] Σ1 st1 m' /\ errno_cellA m'
              /\ (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g])
              /\ cstr bsegs m' P path /\ acc bsegs m' P (zlen path + 1) /\ goS_slk m' P path).
    { intros m' MU' WM' MI'.
      assert (HPhi : P + zlen path + 1 <= lo) by lia.
      assert (HPin1 : In (fP, kP) (rt_frames RT Σ1)) by (rewrite Efr1; exact HPin').
      pose proof (af_frames_range RT AF Σ1 m2 fP kP HART2 HPin1) as (_ & _ & _ & FPL).
      pose proof (FPL A 248 HinL) as FPA.
      assert (Hzp : 0 <= zlen path) by (unfold zlen; lia).
      assert (HUT : usp + 16 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
      assert (SH1 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp + -176, usp)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| exact I]. }
      assert (SH2 : forall y, 0 <= y < 2 ^ 47 -> disjoint_from [(usp - 176, usp); (A, A + 248)] (shad y) 1).
      { intros y Hy. unfold shad, SHB. pose proof (Z.div_le_mono y (2 ^ 47) 8 ltac:(lia) ltac:(lia)).
        pose proof (Z.div_pos y 8 ltac:(lia) ltac:(lia)). change (2 ^ 47 / 8) with 17592186044416 in *.
        cbn [disjoint_from]. split; [lia| split; [lia| exact I]]. }
      destruct HPc as [HPb HPrc].
      assert (HPb1 : bytes_at bsegs m1 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_transport bsegs _ m0 m1 _ _ HPb MU1). rewrite goA_len. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (HPb2 : bytes_at bsegs m2 P (gz_bytes (path ++ [0]))).
      { apply (bytes_at_agree bsegs m1 m2 _ _ HPb1). intros xw Hxw. rewrite goA_len in Hxw.
        exact (Hclkeep c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) xw Hfr2 HPcl1 Hxw I). }
      assert (HPa1 : acc bsegs m1 P (zlen path + 1)).
      { apply (goH_acc_tr _ m0 m1 _ _ ACCP MU1). intros i Hi. apply SH1. lia. }
      assert (HPa2 : acc bsegs m2 P (zlen path + 1))
        by exact (Hclacc c s0st st1 m1 m2 (wz (usp + -176)) [] P (zlen path + 1) fP kP Hfr2 HPin ltac:(lia) HP1 ltac:(lia)
                     (fun _ _ => I) HPa1).
      split.
      { apply (goI_write2 addr env frame client cl_live cl_frames RT AF c s0st m0 Σ0 usp lo tp Hlaws USP SPH
                 _ Σ1 st1 m2 m' A 248 [] HI2 Henv0); try assumption; [| lia| lia].
        cbn. left. reflexivity. }
      split.
      { destruct EN0 as [ev Hev].
        assert (Hev1 : rw_cells bsegs m1 (TP_A - 164) [C4 ev]).
        { apply (rw_cells_transport bsegs _ m0 m1 _ _ Hev MU1 WM1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold TP_A. split; [lia| exact I]. }
        destruct (goS_errno_frame _ _ _ _ _ Hfr2 (ex_intro _ ev Hev1)) as [ev2 Hev2]. exists ev2.
        apply (rw_cells_transport bsegs _ m2 m' _ _ Hev2 MU' WM'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold TP_A. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split.
      { destruct SSP0 as (sg & Hsg).
        assert (Hsg1 : ro_cells bsegs m1 D_iface.SSP_GUARD [C8 sg]).
        { apply (ro_cells_transport bsegs _ m0 m1 _ _ Hsg MU1). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
          unfold D_iface.SSP_GUARD. split; [lia| exact I]. }
        destruct (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) (ex_intro _ sg Hsg1)) as (sg2 & Hsg2). exists sg2.
        apply (ro_cells_transport bsegs _ m2 m' _ _ Hsg2 MU'). cbn [disjoint_from cells_size csize Nat.add Z.of_nat].
        unfold D_iface.SSP_GUARD. unfold SEGTOP_A in HAseg. split; [lia| split; [lia| exact I]]. }
      split; [split; [| exact HPrc]|].
      - apply (bytes_at_transport bsegs _ m2 m' _ _ HPb2 MU'). rewrite goA_len. cbn [disjoint_from].
        split; [lia|]. split; [lia| exact I].
      - split; [apply (goH_acc_tr _ m2 m' _ _ HPa2 MU'); intros i Hi; apply SH2; lia|].
        pose proof (goS_slk_of m0 P path SLK0) as SL0.
        pose proof (goS_slk_munch _ m0 m1 P path SL0 MU1 HP8 HPL ltac:(cbn [disjoint_from]; split; [lia| exact I]))
          as SL1.
        pose proof (goS_slk_frame s0st st1 m1 m2 (wz (usp + -176)) [] P path SL1 Hfr2
                      (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia))
                      (fun _ _ => I) HP8 HPL) as SL2.
        exact (goS_slk_munch _ m2 m' P path SL2 MU' HP8 HPL
                 ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])). }
    destruct Hhp as (j0' & Hhp). destruct (parse_mode mode mode0) as [pm|] eqn:Ep.
    + destruct (goA_rej pm) eqn:Erej; cbv iota in Hhp |- *.
      * (* a mode gz_open rejects: the free of the state, NULL *)
        unfold goA_rej in Erej. destruct (pm_mode pm =? GZ_NONE) eqn:E1; cbv iota.
        2: (destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)) eqn:E2; cbv iota;
            [| rewrite ?E1, ?E2 in Erej; cbn [orb] in Erej; rewrite Erej; cbv iota]).
        all: destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                              & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                              & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
        all: destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
        all: apply (goS_toA 0).
        all: apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
                      s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
          [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
          | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
          | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
      * (* a mode gz_open opens with: strlen's call, handed to REST *)
        unfold goA_rej in Erej. apply orb_false_elim in Erej as [E1 E2].
        apply orb_false_elim in E1 as [E1a E1b].
        rewrite E1a, E1b, E2. cbv iota.
        refine (REST pm p Σ1 st1 c3 eq_refl ltac:(unfold goA_rej; rewrite E1a, E1b, E2; reflexivity) _).
        destruct Hhp as (ra & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s5' & s7' & s9' & s10' & t3' & t4'
                         & t5' & t6' & m3 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & FR3 & CL3 & ST3 & MU3 & WM3
                         & MI3).
        destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & SSP3 & HPc3 & HPa3 & SLK3).
        destruct (asta_unpin RT Σ0 PMc (cfg_model cf) _ c1 HA1) as [_ Ho1].
        destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model c2) _ c3 HA3) as [_ Ho3].
        exists ra, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', s5', s7', s9', s10', t3', t4', t5', t6', F2, fc2, m3,
          j0', k8, k16, k24, k32, b0, b1, b2, b3, b4, b4b, b5, (pin (fun _ => True) (cfg_model c2)).
        split; [exact HA3|].
        split; [exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))|].
        split; [exact (pin_mat_stable (fun _ => True) _ mat_stable_true)|].
        split; [exact Hfc2|].
        split; [exact (obsF_trans' _ _ _ (obsF_trans' _ _ _ Ho1 Ho2) Ho3)|].
        split; [exact HI3|].
        split; [exact HA0|]. split; [exact HA16|]. split; [exact HAlo|]. split; [exact AOFF|].
        split; [exact FR3|]. split; [exact CL3|]. split; [exact EN3|]. split; [exact SSP3|]. split; [exact HPc3|].
        split; [exact HPa3|]. split; [exact SLK3|].
        split; [exact (Hclframe c s0st st1 m1 m2 (wz (usp + -176)) [] P 16 Hfr2
                         (Hclsp c s0st (wz usp) (wz (usp + -176)) P 16 HPcl ltac:(rewrite E176, Eu; lia)))|].
        split; [first [exact Ecr1| lia]| exact Hlv1].
    + (* an unparsable mode: the free of the state, NULL *)
      cbv iota.
      destruct Hhp as (ra & t0' & t1' & t2' & s0' & s1' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5' & s6'
                       & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & m3 & k8 & k16 & k24 & k32 & md & dr & lvl
                       & strat & b0 & b1 & b2 & b3 & b4 & b4b & b5 & -> & Hs0' & FR3 & CL3 & ST3 & MU3 & WM3 & MI3).
      destruct (AFTER m3 MU3 WM3 MI3) as (HI3 & EN3 & _ & _ & _ & _).
      apply (goS_toA 0).
      apply (goS_free p Σ1 st1 m3 j0' k8 k16 k24 k32 ra t0' t1' t2' s0' s1' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
               s8' s9' s10' s11' t3' t4' t5' t6' (pin (fun _ => True) (cfg_model c2)) c3 F2 fc2 Hfc2 HI3 FR3 EN3);
        [lia| pose proof Hcr2; change (mcost 248) with 134217728 in *; change (mcost 1) with 134217728 in *; lia
        | pose proof Hlv2; lia| exact (pin_fdfs_only (fun _ => True) _ (fun _ _ _ _ _ => I))
        | exact (pin_mat_stable (fun _ => True) _ mat_stable_true)| exact HA3].
Qed.

Lemma goF_rest : forall (path mode : list Z) (pm : gzmode) (p : ptr) (Σ : rts RT) (st : St) (cf0 cf1 : config)
    (fP : Z) (kP : nat),
  zlen path < 16 -> In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 ->
  parse_mode mode mode0 = Some pm -> goA_rej pm = false ->
  goAt_sq path pm p Σ st (cfg_model cf0) cf1 ->
  implMA bsegs node nstep obsF (goM_k path p pm) st goQ cf1.
Proof.
  intros path mode pm p Σ st cf0 cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej
    (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s5 & s7 & s9 & s10 & t3 & t4 & t5 & t6 & F1 & fc1 & m1 &
     j0 & k8 & k16 & k24 & k32 & b0 & b1 & b2 & b3 & b4 & b4b & b5 & PMc1 & HA & Hfdo & Hms & Hfc & Ho & HI & HA0 & HA16 & HAlo & AOFF
     & FR & HCc & EN & SSP & HPc & HPa & SLK & HPcl & Hcr & Hlv).
  pose proof HI as (Henv & Hfr & MI & HART & Hst' & Hl & Hcl & Hcf & Hbd & Efr & Esp & Evsh & Hlk).
  pose proof CALL0 as (STK0 & LOW0 & LRT0 & UT0 & U160).
  pose proof goS_sp176 as E176. pose proof goS_usp as Eu.
  rewrite Eu in STK0, LRT0, UT0, U160.
  unfold RT_STACK in Hstk_rt, LRT0.
  assert (LO : lo <= usp - 176) by (pose proof (Hstk_c CMalloc); pose proof (Hcstk CMalloc); lia).
  pose proof (Hstk_c CStrlen) as HsS. pose proof (Hcstk CStrlen) as HcS.
  assert (U16' : (usp + -176) mod 16 = 0)
    by (replace (usp + -176) with (usp + (-11) * 16) by lia; rewrite Z.mod_add by lia; exact U16).
  assert (Hpl0 : 0 <= zlen path) by (unfold zlen; lia).
  assert (HPin' : In (fP, kP) (rt_frames RT Σ)) by exact (Hcf _ HPin).
  assert (HinL : In (addr p, 248) (rt_live RT Σ)) by (inversion Hl; assumption).
  destruct (goK_cells_full m1 (addr p) _ _ _ _ _ _ _ _ _ _ _ HCc) as [J HC].
  assert (Hpm : goA_pm_ok pm)
    by exact (goA_parse_ok mode mode0 pm Ep ltac:(split; [left; reflexivity| left; reflexivity])).
  assert (Hlv0 : goS_lvl_ok pm) by exact (goS_lvl_parse mode mode0 pm Ep goS_lvl_mode0).
  (* the jal to strlen *)
  eapply (goF_evt_eq _ _ _ Σ PMc1 (cfg_model cf1)).
  { exact Hms. }
  { exact (asta_pin RT Σ PMc1 _ cf1 HA). }
  { intros ms <-. apply goA_w4s. }
  intros ms1 c1 Hm1 HA1. subst ms1.
  destruct (asta_unpin RT Σ PMc1 (cfg_model cf1) _ c1 HA1) as [_ Ho1].
  apply (goF_ret_unbind (zlen path) (fun _ => goM_k path p pm)).
  replace 0x47384 with (cpc_of CStrlen) in HA1 by (rewrite Hcpc_s; reflexivity).
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  1: exact (goS_cc_retv _ _ _ _ _ _ _ _ _ _ _ _ _ (Hstrlen [(p, GZ_STATE_SIZE)] P fP kP path ltac:(lia))).
  15: exact HA1.
  - exact (goI_envA addr env frame cl_live cl_frames RT c s0st m0 Σ0 usp lo tp _ _ _ _ HI HTP).
  - split; [exact HPc|]. split; [exact HPin|]. split; [exact HP1|]. split; [lia|].
    split; [exact (goS_slack m1 P path SLK)| reflexivity].
  - apply Forall_cons; [| apply Forall_nil]. intros _.
    split; [exact HPa| right; left; exists fP, kP; split; [exact HPin'| lia]].
  - rewrite E176. lia.
  - rewrite E176. exact U16'.
  - exact Hfc.
  - exact (pin_fdfs_only PMc1 _ Hfdo).
  - exact (pin_mat_stable PMc1 _ Hms).
  - exact HART.
  - split; [rewrite E176; exact Hst'|]. split; [rewrite Esp; exact LOW0|].
    split; [rewrite E176; unfold RT_STACK; lia|]. split; [rewrite E176; lia|]. rewrite E176. exact U16'.
  - rewrite E176, (rt_ceil_vsh RT Σ0 Σ Evsh). lia.
  - rewrite Efr. lia.
  - change (mcost 248) with (mcost 1) in Hcr. pose proof CRB0. pose proof Hcr2.
    assert (0 <= mcost 1) by (unfold mcost; cbn; lia). lia.
  - pose proof LVB0. pose proof Hlv2. lia.
  - intros r st' cf' (Σ' & HA' & Efr' & Ecr' & Esp' & Evsh' & Hlv' & Hlk').
    destruct (GzWalkAS.asta_eq RT Σ' _ _ cf' HA') as (ms & (Hpost & Haft) & HAe). clear HA'.
    destruct Hpost as (u0 & u1 & u2 & h0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
    destruct HR as (-> & ->).
    destruct Haft as (HART2 & Hmi2 & Hstk2). simpl in HART2, Hmi2, Hstk2. rewrite E176 in Hstk2.
    rewrite (ret_pc_even GOA_RS) in HAe by (unfold GOA_RS; lia).
    pose proof (goI_call addr env frame client cl_live cl_frames RT c s0st m0 Σ0 usp lo tp Hlaws USP _ _ Σ Σ' st st'
                  m1 m2 [] HI Henv2 Hfr2 (fun _ _ => I) HART2 Hmi2 Hstk2 Efr' Esp' Evsh' Hlk') as HI2.
    pose proof (goS_fr_carry _ _ _ _ _ _ Hfr2 FR ltac:(cbn; lia) (fun _ _ => I)) as FR2.
    assert (HC2 : rw_cells bsegs m2 (addr p) (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J)).
    { apply (rw_cells_agree bsegs m1 m2 _ _ HC).
      change (Z.of_nat (cells_size (goA_full (pm_mode pm) (goA_dir pm) (pm_level pm) (pm_strategy pm) J))) with 248.
      eapply keeps_agree_iv; [exact Hkp2| cbn; left; reflexivity| lia| unfold GZ_STATE_SIZE; lia]. }
    pose proof (goS_errno_frame _ _ _ _ _ Hfr2 EN) as EN2.
    pose proof (goS_ssp_frame _ _ _ _ _ _ Hfr2 (fun _ _ => I) SSP) as SSP2.
    assert (HPcl2 : client c st' (wz (usp + -176)) P 16) by exact (Hclframe c st st' m1 m2 _ [] P 16 Hfr2 HPcl).
    assert (HPcln : client c st (wz (usp + -176)) P (zlen path + 1))
      by (apply (L_csub c st (wz (usp + -176)) P 16); [exact HPcl| lia| lia| lia]).
    assert (HPc2 : cstr bsegs m2 P path).
    { destruct HPc as [HPb HPr]. split; [| exact HPr]. apply (bytes_at_agree bsegs m1 m2 _ _ HPb).
      intros xw Hxw. rewrite goA_len in Hxw.
      exact (Hclkeep c st st' m1 m2 _ [] P (zlen path + 1) xw Hfr2 HPcln Hxw I). }
    assert (HPa2 : acc bsegs m2 P (zlen path + 1))
      by exact (Hclacc c st st' m1 m2 _ [] P (zlen path + 1) fP kP Hfr2 HPin
                 ltac:(pose proof (af_frames_range RT AF Σ m1 fP kP HART HPin') as (? & _); lia) HP1 ltac:(lia)
                 (fun _ _ => I) HPa).
    pose proof (goS_slk_frame st st' m1 m2 _ [] P path SLK Hfr2 HPcl (fun _ _ => I) HP8 HPL) as SLK2.
    assert (HinL2 : In (addr p, 248) (rt_live RT Σ'))
      by (pose proof HI2 as (_ & _ & _ & _ & _ & Hl2 & _); inversion Hl2; assumption).
    exact (goF_m2 path pm p Σ' st' m2 j0 k8 k16 k24 k32 J fP kP _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ (fun _ => True) cf' F2 fc2 HI2 FR2 HC2 EN2 SSP2 HPc2 HPa2 SLK2 HPcl2 HPin HP1 HP2 HP8 HPL
             HinL2 HA0 HA16 HAlo AOFF Hpm Erej Hlv0 ltac:(lia) ltac:(lia) Hfc2 fdfs_only_true mat_stable_true
             (asta_true RT Σ' _ _ cf' HAe)).
Qed.

Lemma goF_main : forall (path mode : list Z) (Mo fP : Z) (kP : nat)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (PMc : Model -> Prop) (cf : config),
  zlen path < 16 -> cstr bsegs m0 P path -> client c s0st (wz usp) P 16 ->
  In (fP, kP) (cl_frames c) -> fP <= P -> P + 16 <= fP + fs_size kP - 8 -> P mod 8 = 0 -> str_slackA m0 P path ->
  cstr bsegs m0 Mo mode -> usp <= Mo ->
  errno_cellA m0 -> (exists g, ro_cells bsegs m0 D_iface.SSP_GUARD [C8 g]) ->
  (exists ras, In (GOA_RA1 :: ras) SITE_TRACES /\ uw_chain USTACK_TOP m0 usp (bv_unsigned cs0) ras) ->
  usp < bv_unsigned cs0 ->
  acc bsegs m0 P (zlen path + 1) ->
  acc bsegs m0 Mo (zlen mode + 1) -> rng_class RT Σ0 Mo (zlen mode + 1) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ0 m0 ->
  ASTA RT Σ0 PMc (eq (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5
                              cs6 cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6 F fc GOA m0)) cf ->
  implMA bsegs node nstep obsF (gzopen gops path mode) s0st goQ cf.
Proof.
  intros path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0 HMc HMo
    EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA.
  apply (goF_head path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1 HP2 HP8 SLK0
           HMc HMo EN0 SSP0 CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART0 HA).
  intros pm p Σ st cf1 Ep Erej Hsq. exact (goF_rest path mode pm p Σ st cf cf1 fP kP HPL HPin HP1 HP2 HP8 Ep Erej Hsq).
Qed.

End Entry.

(** gzopen's entry on the ASan image. *)
Hypothesis Hpc_go : pc_of FGzopen = GOA.

(** ** gzopen_okAW *)
Theorem gzopen_okAW : gzopen_stmtAW gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzopen_stmtAW, call_contract_AWe.
  intros path mode P Mo fP kP HPL HML ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HE Hpre HS0 CHAIN HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  destruct Hpre as (-> & -> & HPc & HPcl & HPin & HP1 & HP2 & HP8 & SLK & HMc & HMo & EN & SSP).
  assert (Hsp' : exists usp, sp = wz usp /\ bv_unsigned sp = usp)
    by (exists (bv_unsigned sp); split; [symmetry; apply Z_to_bv_bv_unsigned| reflexivity]).
  destruct Hsp' as (usp & -> & Eu). rewrite Eu in HS0, CHAIN, Hlo, Hsp, Hceil, HMo.
  pose proof Hcall as (STK0 & LOW0 & LRT0 & UT0 & U160). rewrite Eu in STK0, LRT0, UT0, U160.
  pose proof (af_sp0_range RT AF Σ m HART) as S0R.
  assert (USP : 176 <= usp < 2 ^ 63) by (unfold RT_STACK, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  pose proof HE as (_ & HTP & _).
  inversion HB as [|x l HBP HB2]. inversion HB2 as [|x' l' HBM _].
  destruct (HBP ltac:(unfold zlen; lia)) as [ACCP _]. destruct (HBM ltac:(unfold zlen; lia)) as [ACCM RNGM].
  rewrite Hpc_go in HA.
  exact (goS_main c s m Σ usp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp P F fc HE HTP Hlo Hsp Hfc Hcall Hceil
           Hfk Hcr Hlv USP UT0 path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1
           HP2 HP8 SLK HMc HMo EN SSP CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART HA).
Qed.

Theorem gzopen_okA : gzopen_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzopen_stmtA, call_contract_Ae.
  intros path mode P Mo fP kP HPL HML ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf HE Hpre HS0 CHAIN HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA.
  destruct Hpre as (-> & -> & HPc & HPcl & HPin & HP1 & HP2 & HP8 & SLK & HMc & HMo & EN & SSP).
  assert (Hsp' : exists usp, sp = wz usp /\ bv_unsigned sp = usp)
    by (exists (bv_unsigned sp); split; [symmetry; apply Z_to_bv_bv_unsigned| reflexivity]).
  destruct Hsp' as (usp & -> & Eu). rewrite Eu in HS0, CHAIN, Hlo, Hsp, Hceil, HMo.
  pose proof Hcall as (STK0 & LOW0 & LRT0 & UT0 & U160). rewrite Eu in STK0, LRT0, UT0, U160.
  pose proof (af_sp0_range RT AF Σ m HART) as S0R.
  assert (USP : 176 <= usp < 2 ^ 63) by (unfold RT_STACK, STACK_WIN, USTACK_TOP, SEGTOP_A in *; lia).
  pose proof HE as (_ & HTP & _).
  inversion HB as [|x l HBP HB2]. inversion HB2 as [|x' l' HBM _].
  destruct (HBP ltac:(unfold zlen; lia)) as [ACCP _]. destruct (HBM ltac:(unfold zlen; lia)) as [ACCM RNGM].
  rewrite Hpc_go in HA.
  exact (goF_main c s m Σ usp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp P F fc HE HTP Hlo Hsp Hfc Hcall Hceil
           Hfk Hcr Hlv USP UT0 path mode Mo fP kP t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PMc cf HPL HPc HPcl HPin HP1
           HP2 HP8 SLK HMc HMo EN SSP CHAIN HS0 ACCP ACCM RNGM Hfd Hms HART HA).
Qed.

End GoS.
