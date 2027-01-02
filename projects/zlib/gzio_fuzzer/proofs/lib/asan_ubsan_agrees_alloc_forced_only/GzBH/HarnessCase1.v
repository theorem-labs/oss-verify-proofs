(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzReadContractsB I_alloca GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessKitEB HarnessWalkS HarnessVlaK HarnessVlaW HarnessCase1W HarnessCase1F.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A C string up to the first NUL (GzH/HarnessPro's lemmas, for the ASan cases). *)
Lemma upto_nul_prefixA : forall l, In 0 l -> exists suf, l = upto_nul l ++ 0 :: suf.
Proof.
  induction l as [|b l IH]; intros H; [contradiction|]. cbn [upto_nul].
  destruct (Z.eqb_spec b 0) as [->|Hb].
  - exists l. reflexivity.
  - destruct H as [H|H]; [congruence|]. destruct (IH H) as [suf E]. exists suf. cbn. f_equal. exact E.
Qed.

Lemma upto_nul_rangeA : forall l, Forall (fun c => 0 <= c < 256) l -> Forall (fun c => 0 < c < 256) (upto_nul l).
Proof.
  induction l as [|b l IH]; intros H; cbn [upto_nul]; [constructor|].
  inversion H; subst. destruct (Z.eqb_spec b 0); [constructor|]. constructor; [lia| apply IH; assumption].
Qed.


(** The copy's length (GzioDecode's [vla_peek]): the input left if it is shorter than the cell, else [S - 1]. *)
Definition vz_len (S : Z) (d : list Z) : Z := if S <=? zlen d then S - 1 else zlen d.

Lemma vz_len_range : forall S d, 1 <= S -> 0 <= vz_len S d <= S - 1 /\ vz_len S d <= zlen d.
Proof. intros S d HS. unfold vz_len, zlen in *. destruct (Z.leb_spec S (Z.of_nat (length d))); lia. Qed.

Lemma bytes_at_firstnA : forall m A (bs : list byte) k, bytes_at bsegs m A bs -> bytes_at bsegs m A (firstn k bs).
Proof. intros m A bs k H. rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H as [H _]. exact H. Qed.

Lemma firstn_repeatA : forall {X} (x : X) n m, firstn n (repeat x m) = repeat x (Nat.min n m).
Proof. intros X x n. induction n as [|n IH]; intros [|m]; cbn; [reflexivity .. | f_equal; apply IH]. Qed.

(** A zero-filled cell (harness patch 03): the copy, zeros, the NUL. *)
Lemma vzero_cell : forall S d, 1 <= S ->
  vla_bytes (vla_peek S d) [] = firstn (Z.to_nat (vz_len S d)) d ++ repeat 0 (Z.to_nat (S - 1 - vz_len S d)) ++ [0].
Proof.
  intros S d HS. pose proof (vz_len_range S d HS) as (L1 & L2).
  unfold vla_bytes, vla_peek. cbn [v_size v_copy]. fold (vz_len S d).
  replace (1 <=? S) with true by (symmetry; apply Z.leb_le; lia).
  assert (LC : length (firstn (Z.to_nat (vz_len S d)) d) = Z.to_nat (vz_len S d))
    by (rewrite length_firstn; unfold zlen in L2; lia).
  rewrite app_nil_l, firstn_app, LC.
  rewrite (firstn_all2 (n := Z.to_nat (S - 1)) (firstn (Z.to_nat (vz_len S d)) d)) by (rewrite LC; lia).
  rewrite firstn_repeatA, <- app_assoc. f_equal. f_equal. f_equal. lia.
Qed.

Section Case1.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
(** The write side's credit terms (GzAW/GzCreditA). *)
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis CR_C : 0 <= C.
Hypothesis CR_K : 0 <= K.
Hypothesis CR_phi : forall d, 0 <= phi d.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** A VLA case calls from below the harness's sp: room for the largest VLA (case 19's 64 KiB) under every callee. *)
Hypothesis STKV : forall fn, stack_of fn + 0x10200 <= FUZZ_STACK_GZ.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.
(** The temp file's write facts off any env (HarnessEpiP's [L_wr_env]). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis AUNPOIS : allocas_unpoison_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
(** The model's cell hooks on the ASan instance (GzInst/GzSt's [g_vla_open] / [g_vla_close]): a zero-filled cell
    gives [vla_bytes v []]; its end does nothing. *)
Hypothesis VLA_OPEN_Z : forall B (v : vla) (k : list Z -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA bsegs node nstep obsF (k (vla_bytes v [])) s Q cf ->
  implMA bsegs node nstep obsF (gbind gops (h_vla_open hops (VZero v)) k) s Q cf.
Hypothesis VLA_CLOSE_A : forall B (k : unit -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA bsegs node nstep obsF (k tt) s Q cf -> implMA bsegs node nstep obsF (gbind gops (h_vla_close hops) k) s Q cf.
Hypothesis PC_PUTS : pc_of FGzputs = HW_GZPUTS.
Hypothesis GZPUTS : gzputs_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.
Hypothesis CR_PUTS_A : forall (f : option G) (n : Z), 0 <= n <= 16 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso C K phi PHI0 (cr_of FGz_init) f n + cr_of FGz_error <= hpot f + cr_of FGzputs.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo C K phi f.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation vla_poison_pre :=
  (vla_poison_pre addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot).
Local Notation vla_world_pre :=
  (vla_world_pre addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS CLAWS PUSH LAWK ZRDK ZRIK).
Local Notation vla_world_preF :=
  (vla_world_preF addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS CLAWS PUSH LAWK ZRDK ZRIK).
Local Notation vla_world_post :=
  (vla_world_post addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 LAWK FDROP ZRDK ZRIK).

Lemma c1_world_postE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65025 -> 0 <= sz <= vS -> lo <= P -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_preG's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS)) ERRNO_IV ->
  (exists ve, rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ2 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m3 m4 ->
  rt_frames RT Σ2 = rt_frames RT Σ1 -> rt_credit RT Σ1 - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ2 ->
  rt_sp0 RT Σ2 = rt_sp0 RT Σ1 -> rt_vsh RT Σ2 = rt_vsh RT Σ1 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ1) + lv_of fn)%nat ->
  gzf s' m4 file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  GzReadContracts.rd_arr bsegs m4 (sp1 - 128 - vla_R vS) sz ->
  (* the unpoison's post *)
  rt_vsh RT Σ3 = aunpois_vsh (sp1 - 96) (rt_ceil RT Σ2) (rt_vsh RT Σ2) ->
  rt_live RT Σ3 = rt_live RT Σ2 -> rt_frames RT Σ3 = rt_frames RT Σ2 -> rt_sp0 RT Σ3 = rt_sp0 RT Σ2 ->
  rt_credit RT Σ3 = rt_credit RT Σ2 ->
  rt_after RT Σ3 (bv_unsigned (wz (sp1 - 160 - vla_R vS))) lo m4 m5 ->
  rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (sp1 - 160 - vla_R vS))) m4 m5 ->
  hworldA (Datatypes.S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP ZPR HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 HE4 RAF4 FRS2 CR2 SP2 VS2
    LV2 GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  (* hcellsP's flag for the cell at sp1 + 8: true before (the input holds the operation's bytes) and after (one more
     operation done) *)
  assert (EF0 : (0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i) = true)
    by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR).
  assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (Datatypes.S i)) = true)
    by (apply Bool.orb_true_iff; right; apply Z.ltb_lt; lia).
  rewrite EF0 in HC3.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts vS ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(first [clear - B2 B3 B4 C0 CE1 CR CR1 CR2 CR3 F3 HS HSZ LO0 LOW LV LV2 RB1 RB2 S1 S2 S3 S4 S5 SP0 SP1 SP2 SP3 W0; lia | lia])); Z.div_mod_to_equations; lia).
  (* errno lies in the image's statics: apart from the fake frame and the live chunks (HarnessKitEB's hw_afterEAr) *)
  pose proof errno_below as EB0. pose proof errno_above as EA0.
  pose proof (af_frames_range RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & FRGr & _).
  rewrite fs_size_2 in FRGr.
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; first [clear - CE1 EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; first [clear - CE EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF4, RAF5, RP5.
  destruct RAF4 as (AR4 & MI4 & ST4).
  destruct RAF5 as (AR5 & MI5 & WM5 & ST5).
  assert (ZA : zlen (pin ++ rest) = zlen pin + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pin) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  assert (INFc : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INF2 : In (f, 2%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; exact INF).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  (* errno lies below the VLA's sp *)
  assert (EVe : D_defs.ERRNO_A + 4 <= V) by (unfold D_defs.ERRNO_A, D_defs.TP_A in *; first [clear - CE1 EA EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  (* the callee's frame at the harness's sp *)
  assert (FRM4h : frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 96)) ERRNO_IV).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  (* the harness's cells across the callee (hcells_afterEA: errno's cell from the callee's post) and across the
     unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f file true rsav).
  { apply (hcells_afterEA m3 m4 usp sp1 f file true rsav HC3); [| | | exact HE4 | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply errno_out; right; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_2; lia | apply errno_out; first [first [clear - EA EA0 EB EB0 EUS EUU EV EVe EVu FRGr HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | unfold SEGTOP_A in *; lia]].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_2; lia
        | apply errno_out; right; unfold shad, SHB in Hx; unfold D_defs.ERRNO_A, D_defs.TP_A in *;
          Z.div_mod_to_equations; lia]. }
  assert (AG5 : forall x : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) V (bv_unsigned x) -> m5 x = m4 x)
    by exact RP5.
  assert (HC5 : hcellsP m5 usp sp1 f file true rsav).
  { destruct HC4 as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                    & (jw & H9w) & (je & H9) & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8)))))
              (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _)
              (conj (ex_intro _ je _) (ex_intro _ ve _)))))))))))).
    all: first [ apply (rw_cells_agree_nw bsegs m4 m5 _ _ H1) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ HV)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H2) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H3)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H5) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw bsegs m4 m5 _ _ H7))
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H8) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9w)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H10) ].
    all: intros x Hx; apply AG5; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia.
    all: first [ left; unfold USTACK_TOP; clear - Hx EV RB1 HS S1 S5; lia
               | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; clear - Hx; lia]
               | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; clear - Hx; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | left; unfold USTACK_TOP; lia | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; lia] | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; lia] ]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk bsegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; first [clear - EA EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; first [clear - CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; first [clear - CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | apply errno_out; right; first [clear - EA EA0 EB EB0 EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]. }
    pose proof (rw_cells_agree_nw bsegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw bsegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         first [clear - CE CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr bsegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw bsegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; first [clear - CE1 EA EUS EUU EV EVe EVu HS HSZ Hx LB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])) as RB5.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells bsegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge bsegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge bsegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); first [clear - CE CE1 EA EUS EV EVe EVu HS HSZ LB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | lia]. }
  (* env: law_A_keep across the unpoison, at the pushed client and the VLA's sp; then the pop to sp1 - 96 *)
  assert (KEEP5 : forall a : word,
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) (bv_unsigned a) ->
             outside (fp_of addr (owned r')) (bv_unsigned a) -> m5 a = m4 a).
  { intros a H0 _ _. rewrite EVu in H0. exact (AG5 a H0). }
  destruct (LAWK Σ2 Σ2 _ s' m4 (owned r') (wz V) tp lo s' m4 m5 (owned r') (wz V) EN4 AR4 (Z.le_refl _) EN4 AR4 KEEP5
              WM5 MI5 ltac:(rewrite EVu; exact ST5)) as [ENV5 FRU5].
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof EN4 as (ENV4 & TP4 & OWN4 & ICL4 & IFR4 & LEN4).
  assert (ENV5' : env (cl_push c (f, 2%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { apply (L_pop _ s' m5 (owned r') (wz (sp1 - 96)) (wz V) tp lo s m (owned r) ENV5 ENV); rewrite ?EUS, ?EVu;
      [lia | exact ST55]. }
  assert (EN5 : envA Σ3 (cl_push c (f, 2%nat)) s' m5 (owned r') (wz (sp1 - 96)) tp lo).
  { refine (conj ENV5' (conj TP4 (conj _ (conj _ (conj _ _))))).
    - rewrite LV3. exact OWN4.
    - rewrite LV3. exact ICL4.
    - rewrite FRS3. exact IFR4.
    - rewrite LV3. exact LEN4. }
  (* the frame since the entry: the changes before the callee, the callee (its footprint errno), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (L_mono c s s' m3 m4 (wz usp) (wz V) ERRNO_IV ERRNO_IV (P5 c (f, 2%nat) s s' m3 m4 (wz V) ERRNO_IV FRM4));
      [rewrite EUU, EVu; first [clear - C0 CE1 EA EUU EV EVe EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | intros x H; exact H]. }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 2%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; first [clear - C0 CE1 EA EUU EV EVe EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | intros x _; exact I]. }
  pose proof (L_trans c s0st s s' m00 m m5 (wz usp) ERRNO_IV FR
                (L_trans c s s s' m m3 m5 (wz usp) ERRNO_IV FR3e (L_trans c s s' s' m3 m4 m5 (wz usp) ERRNO_IV FRG FRU)))
    as FR'.
  (* the handle after: its blocks are live chunks of Σ2, which the unpoison keeps *)
  assert (GZF5 : gzf s' m5 file r').
  { destruct r' as [g|]; [| exact GZF4].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s' s' m4 m5 file g GZF4
             (proj1 (API4 g eq_refl))).
    intros x Hx. split; [| apply WM5].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ2)) by (rewrite Forall_forall in OWN4; exact (OWN4 (p, n) Hpn)).
    apply AG5. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  (* the input left: the client's own chunk *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pin) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pin + zlen rest)); [exact CL | lia | lia | lia]).
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pin
                                            /\ dp + zlen pin + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pin <= bv_unsigned x < dp + zlen pin + zlen rest -> m5 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    assert (INL2 : In (p, n) (rt_live RT Σ2)) by (apply ICL4; rewrite P1; exact IN).
    pose proof (af_live_range RT AF Σ m p n AR INL) as (_ & _ & LR).
    rewrite AG5 by (right; right; left; exists p, n; split; [exact INL2 | lia]).
    rewrite (L_ckeep _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) x FRM4h CLs) by
      (first [clear - DLEN DLO DPOS EA EUS EUU EV EVu HS HSZ Hx LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0 ZA ZP ZPR ZR; lia | apply errno_out; first [first [clear - EA EA0 EB EB0 EUS EUU EV EVe EVu HS HSZ Hx LO0 LOW LR Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | unfold SEGTOP_A in *; lia] | lia]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | first [clear - EA EUS EUU EV EVu HS HSZ Hx LO0 LOW LR Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]] | first [clear - CE DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW LP RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | first [clear - CE DLO EA EUS EUU EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]]. }
  pose proof (L_cfr _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) FRM4h CLs) as CL'.
  assert (DA' : bytes_at bsegs m5 (dp + zlen pin) (gz_bytes rest)
                /\ (0 < zlen rest -> acc bsegs m5 (dp + zlen pin) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      assert (IN' : In (p, n) (rt_live RT Σ3)) by (rewrite LV3; apply ICL4; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ3 m m5 (dp + zlen pin) rest p n DATA KP AR5 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m5 (dp + zlen pin) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  (* the runtime's stack shadow back whole *)
  assert (AP : apois_R A vS = sp1 - 128) by (subst A; unfold apois_R; Z.div_mod_to_equations; lia).
  assert (VSH5 : rt_vsh RT Σ3 = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0).
  { destruct (vsh_head vsh (zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0) LVS) as (b & v & Ebv & NZ).
    rewrite <- VSH in Ebv.
    rewrite VS3, (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1, VS2, VS1, CE, Ebv.
    rewrite (aunpois_restore A vS (sp1 - 96) V b v); [rewrite <- Ebv; exact VSH | | lia | rewrite AP; lia | | lia
      | exact NZ].
    - subst A. Z.div_mod_to_equations. lia.
    - Z.div_mod_to_equations. lia. }
  assert (HC5' : hcellsP m5 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (Datatypes.S i))) rsav)
    by (rewrite EF1; exact HC5).
  refine (conj E0 (conj A0 (conj FR' (conj EN5 (conj GZF5 (conj MOK4 (conj API4 (conj HC5'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR5 (conj MI5 (conj _ (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj VSH5 (conj LVS (conj C0 SZ4))))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - exact (stk_merge bsegs m5 _ V _ ST5 ST55 ltac:(first [clear - AP CE CE1 DLO EA EUS EV EVe EVu HS HSZ LO0 LOW LP RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia])).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

(** The case from 0x86e3c, where its two size paths meet, for a cell of [S] bytes (1 to 16); on the both image the
    handle stays in the frame's cell at sp1 + 72 (read at gzputs' call), s2 is the fake frame's shadow all through,
    s10 the cell's size (-1 at the exit). *)
Lemma c1_main : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (S : Z)
    (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 s5v s6v s9v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (ms0 : machine_state) (cf : config),
  (k <= 1)%nat -> 1 <= S <= 16 -> 0 < zlen pre ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = c1_mid_st sp1 usp f (Z.of_nat k) (dp + zlen pre) (zlen rest) S ra gp tp t0 t1 t2 a0' a1' a2 a3 a4
             a5 a6 a7 s5v s6v s9v s11v t3 t4 t5 t6 F fc m) ms0 ->
  implMA bsegs node nstep obsF (run_op_p gops hops gfuel r (GPuts (vla_peek S rest))) s
    (at_joinA k (fs ++ [FGzputs]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf.
Proof using AF APOIS AUNPOIS CLAWS CRED CR_PUTS_A GBIND GRET GZPUTS HPOT0 HPOT_BACK Hnobs LAWK LAWS LV24 L_csub L_wr_env MCPY MSET PC_PUTS PUSH STKB STKV VLA_CLOSE_A VLA_OPEN_Z ZRDK ZRIK.
  intros until cf. intros HK HS HPRE HW FRM ROOM FDO MST HA WALK.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (pre ++ rest) FGzputs ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (pre ++ rest) FGzputs ltac:(lia) HW) as BCr.
  pose proof HW as (E0 & A0 & _ & _ & _ & _ & _ & HC0 & DATA & DRNG & ACC0 & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _ & INC & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  assert (RB : vla_R S = 32) by (unfold vla_R; Z.div_mod_to_equations; lia).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _ & _).
  destruct HC0 as ((j0 & j16 & j1 & w8 & HF & _) & (vb & HV & VB) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP, STACK_WIN in S4, S5, LOW, W0.
  (* the input left, and the copy *)
  set (dq := dp + zlen pre) in *. assert (Edq : dq = dp + zlen pre) by reflexivity.
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZPR : 0 < zlen (pre ++ rest)) by (rewrite ZA; lia).
  pose proof (vz_len_range S rest ltac:(lia)) as (VL1 & VL2).
  set (len := vz_len S rest) in *. assert (Elen : len = vz_len S rest) by reflexivity.
  set (cpy := firstn (Z.to_nat len) rest) in *.
  assert (LCP : length cpy = Z.to_nat len) by (unfold cpy; rewrite length_firstn; unfold zlen in VL2; lia).
  set (cell := vla_bytes (vla_peek S rest) []) in *.
  assert (ECELL : cell = cpy ++ repeat 0 (Z.to_nat (S - 1 - len)) ++ [0]) by exact (vzero_cell S rest ltac:(lia)).
  cbn [run_op_p].
  (* the VLA and its probe, to __asan_alloca_poison *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-. eapply evt_cut; [exact WALK |]. intros ms1 (a0' & a1' & ->).
    eapply c1_vla with (lo := lo); [lia | lia | lia | lia | exact HS | exact STK | exact MI]. }
  intros c1 HA1.
  apply VLA_OPEN_Z. fold cell. cbv beta.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m1 & jp & -> & MU1 & WM1 & MI1 & ST1 & FR1) & HA1'). clear HA1.
  pose proof (vla_poison_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest)
                S m1 jp HW ltac:(lia) MU1 WM1 MI1 ST1 FR1) as (A32 & SPA & CEIL1 & CEIL2 & AR1 & COK1).
  set (V := sp1 - 160 - vla_R S) in *. assert (EV : V = sp1 - 160 - vla_R S) by reflexivity.
  set (A := sp1 - 128 - vla_R S) in *. assert (EA : A = sp1 - 128 - vla_R S) by reflexivity.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; first [clear - EA EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SPA W0; lia | lia]).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; first [clear - AL EA EV EVu HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]).
  (* the poison, by its contract *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc (cfg_model cf) c1 HA1').
  2: { destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1') as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (APOIS Σ (pin PMc (cfg_model cf)) (wz C1_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz S)
             a2 a3 a4 a5 a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
             (wz V) (wz A) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v t3 t4 t5 t6 F fc m1 A S
             lo (pin_mat_stable PMc _ MST) eq_refl eq_refl A32 ltac:(lia) SPA CEIL1 CEIL2 AR1 MI1 COK1). }
  { intros c0 E. exact E. }
  intros c2 (Σ1 & VSp & LVp & FRSp & SPp & CRp & ALp & HA2).
  eexists Σ1, _. split; [exact HA2 |].
  (* the base into the last-VLA cell, then __asan_memset's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc (cfg_model cf) _
            (fun ms => exists m2 m3 : mem,
                 rt_after RT Σ1 (bv_unsigned (wz V)) lo m1 m2
                 /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz V)) m1 m2
                 /\ (exists (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
                       ms = entry_st (wz C1_RA2) (wz V) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz A) (wz 0) (wz S)
                              a3' a4' a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                              (wz V) (wz A) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v
                              t3' t4' t5' t6' F' fc e_asan_memset m3)
                 /\ munch [(sp1 + 128, sp1 + 136)] m2 m3 /\ wmono bsegs m2 m3 /\ mem_inv bsegs m3
                 /\ rw_cells bsegs m3 (sp1 + 128) [C8 (wz V)])); [exact MST | exact HA2 | |].
  { intros ms (v & m2 & RET & RAF2 & RP2).
    destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite (ret_pc_even C1_RA1) by (unfold C1_RA1; lia).
    pose proof RAF2 as (_ & MI2 & _ & _).
    assert (AG12 : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 -> m2 x = m x).
    { intros x Hx. rewrite RP2 by (rewrite EVu; left; unfold USTACK_TOP; lia). apply MU1. cbn [outside].
      split; [lia | exact I]. }
    assert (HF2 : hframe m2 sp1 f (wz file) w8 j0 j16 j1).
    { unfold hframe. apply (rw_cells_agree_nw bsegs m m2 sp1 _ HF). intros x Hx. apply AG12.
      cbn [cells_size csize Nat.add] in Hx. first [clear - AL EA EUS EV EVu HS Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]. }
    assert (HV2 : rw_cells bsegs m2 (sp1 + 128) [C8 (wz vb)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ HV). intros x Hx. apply AG12. cbn [cells_size csize Nat.add] in Hx. first [clear - AL EA EUS EV EVu HS Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]. }
    eapply evt_mono; [eapply (c1_store_memset sp1 usp f V A vb S (wz file) w8 j0 j16 j1); [exact HF2 | exact HV2 | exact MI2
      | first [clear - EA EV EVu HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SPA W0; lia | lia] | first [clear - AL EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] | first [clear - AL EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]] |].
    intros ms' (m3 & -> & MU3 & WM3 & MI3 & CELL3 & _). exists m2, m3.
    split; [exact RAF2 |]. split; [exact RP2 |].
    split; [exists t0', t1', t2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity |].
    split; [exact MU3 |]. split; [exact WM3 |]. split; [exact MI3 | exact CELL3]. }
  intros c3 HA3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3) as (ms3 & (m2 & m3 & RAF2 & RP2 & (t0' & t1' & t2' & a3' & a4' & a5' & a6'
              & a7' & t3' & t4' & t5' & t6' & F' & ->) & MU3 & WM3 & MI3 & CELL3) & HA3'). clear HA3.
  pose proof (vla_world_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) S m1 m2 m3
                jp Σ1 ltac:(lia) HW MU1 WM1 FR1 VSp LVp FRSp SPp RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (EN3 & FR3 & GZF3 & HC3 & VLA3 & AR3 & STK3 & CE1 & AG & WM03).
  (* the cell [A, A + S): addressable after the poison *)
  assert (ACC3 : forall mm, ART RT Σ1 mm -> acc bsegs mm A S).
  { intros mm ARmm. apply (apois_acc RT AF Σ1 mm A S (rt_ceil RT Σ) (rt_vsh RT Σ) ARmm VSp);
      [rewrite CE1; first [clear - A32 AL CE1 CEIL1 CEIL2 EA EUS EV EVu Elen HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 W0; lia | lia] | lia | lia | first [clear - A32 CEIL1 CEIL2 EA EUS EV EVu HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SPA W0; lia | lia] | exact CEIL1]. }
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof PUSH as (P1 & _ & _ & _ & _ & _ & _ & _ & _).
  (* the copy's source: the input left, in a live chunk, kept since the case's start *)
  destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2).
  assert (INL : In (p, n) (rt_live RT Σ1)) by (rewrite LVp; apply ICL; rewrite P1; exact IN).
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  replace (dp + Z.of_nat (length pre)) with dq in DATA by (unfold dq, zlen; lia).
  assert (LGB : Z.of_nat (length (gz_bytes cpy)) = len) by (unfold gz_bytes; rewrite length_map, LCP; lia).
  assert (DCPY3 : bytes_at bsegs m3 dq (gz_bytes cpy)).
  { assert (DCPY : bytes_at bsegs m dq (gz_bytes cpy)).
    { unfold cpy, gz_bytes. rewrite <- firstn_map. apply (bytes_at_firstnA m dq _ (Z.to_nat len) DATA). }
    apply (bytes_at_agree bsegs m m3 dq _ DCPY). intros x Hx. rewrite LGB in Hx.
    apply AG; [right; right; left; exists p, n; split; [apply ICL; rewrite P1; exact IN | first [clear - AL EA EUS EV EVu Edq HS Hx LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL2 W0 ZA ZP; lia | lia]] | first [clear - AL CE1 DLO EA EUS EV EVu Edq HS Hx LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL2 W0 ZA; lia | lia] | first [clear - AL CE1 DLO EA EUS EV EVu Edq HS Hx LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL2 W0 ZA; lia | lia]]. }
  assert (HF3 : hframe m3 sp1 f (wz file) w8 j0 j16 j1).
  { unfold hframe. apply (rw_cells_agree_nw bsegs m m3 sp1 _ HF). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG; [left; unfold USTACK_TOP; first [clear - AL CE1 CEIL1 CEIL2 EA EUS EV EVu Elen HS Hx LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 W0; lia | lia] | lia | lia]. }
  pose proof VLA3 as (jv & VL3).
  (* the fill: memset, memcpy, the NUL, to gzputs' entry (GzBH/HarnessCase1F) *)
  eapply (c1_fill RT AF nstep Hnobs MSET MCPY _ s _ Σ1 PMc (cfg_model cf) c3 sp1 usp f lo S dq (zlen rest) len
            (Z.of_nat k) p n cpy (wz file) w8 j0 j16 j1 jv m3 gp tp t0' t1' t2' a3' a4' a5' a6' a7' s11v t3' t4' t5' t6' F' fc
            FDO MST HS S2 ltac:(first [clear - DLO EA EUS EV EVu HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(first [clear - AL CE1 DLO EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(first [clear - AL CE1 EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(rewrite SPp, SP0; unfold STACK_WIN; lia) RB
            eq_refl ltac:(first [clear - DLEN DLO EA EUS EV EVu Edq Elen HPRE HS LO0 LOW Q2 RB1 RB2 S1 S2 S3 S4 S5 VL2 W0 ZA ZP ZPR ZR; lia | lia]) VL1 ltac:(first [clear - BF BL EA EUS EV EVu Elen HS LCP LENO LGB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 VL1 VL2 W0; lia | lia]) ltac:(first [clear - DPOS EA EUS EV EVu Edq HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0 ZP; lia | lia]) ltac:(first [clear - DLO EA EUS EV EVu Edq Elen HS LCP LGB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB VL1 VL2 W0 ZA; lia | lia]) INL ltac:(first [clear - EA EUS EV EVu Edq HS LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0 ZP; lia | lia]) ltac:(first [clear - EA EUS EV EVu Edq Elen HS LCP LGB LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 VL1 VL2 W0 ZA; lia | lia]) DCPY3 AR3 MI3 STK3 VL3 HF3
            ACC3 HA3').
  intros m3c c7 x2 w0 w1 w2 e3 e4 e5 e6 e7 w3 w4 w5 w6 F6 FL WMf MIc ARc STc SVc BYC WRc HA7.
  assert (STP : stk bsegs m1 (sp1 - 4192) (sp1 - 96)).
  { pose proof (stk_of_rw_cells bsegs m1 _ _ FR1) as SF. first [change (cells_size _) with 4096%nat in SF | cbn [cells_size csize Nat.add] in SF].
    replace (sp1 - 4192 + Z.of_nat 4096) with (sp1 - 96) in SF by lia. exact SF. }
  rewrite LVp, FRSp in FL.
  pose proof (vla_world_preF (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) S
                (sp1 - 4192) m1 m2 m3 m3c Σ1 ltac:(lia) HW MU1 WM1 STP ltac:(first [clear - AL CE1 DLO EA EUS EV EVu HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(lia) VSp LVp FRSp SPp RAF2 RP2
                MU3 WM3 MI3 CELL3 FL WMf MIc ARc STc SVc)
    as (EN3c & FR3c & GZF3c & HC3c & VLA3c & _ & _ & _ & AGc & _).
  (* gzputs' string: the cell up to its first NUL *)
  set (str := upto_nul cell) in *.
  assert (CELLR : Forall (fun x => 0 <= x < 256) cell).
  { rewrite ECELL. apply Forall_app. split; [| apply Forall_app; split; [apply Forall_forall; intros y Hy;
      apply repeat_spec in Hy; lia | repeat constructor; lia]].
    unfold cpy. apply Forall_app in DRNG. destruct DRNG as [_ DR]. apply Forall_forall. intros y Hy.
    apply (proj1 (Forall_forall _ _) DR). rewrite <- (firstn_skipn (Z.to_nat len) rest). apply in_or_app. left.
    exact Hy. }
  assert (IN0 : In 0 cell) by (rewrite ECELL; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  destruct (upto_nul_prefixA cell IN0) as (suf & ESUF). fold str in ESUF.
  assert (LCELL : Z.of_nat (length cell) = S).
  { rewrite ECELL, !length_app, repeat_length, LCP. cbn [length]. lia. }
  assert (LSTR : 0 <= zlen str <= S - 1).
  { pose proof LCELL as L. rewrite ESUF, length_app in L. cbn [length] in L. unfold zlen. lia. }
  change (sp1 - 128 - vla_R S) with A in BYC, WRc.
  change (sp1 - 160 - vla_R S) with V in HA7.
  rewrite <- ECELL in BYC.
  assert (CSTR : GzContracts.cstr bsegs m3c A str).
  { split; [| exact (upto_nul_rangeA cell CELLR)].
    pose proof BYC as B. rewrite ESUF in B.
    replace (str ++ 0 :: suf) with ((str ++ [0]) ++ suf) in B by (rewrite <- app_assoc; reflexivity).
    unfold gz_bytes in B |- *. rewrite map_app in B. apply bytes_at_app in B. exact (proj1 B). }
  (* gzputs' slack after the NUL, to the next 8-byte boundary: the VLA's bytes past the string *)
  pose proof VLA3c as (jvc & VLc).
  pose proof VLc as [[(LJ & _) VBc] _]. cbn [cells_bytes cbytes] in VBc. rewrite app_nil_r in VBc.
  assert (LJ' : length jvc = Z.to_nat (vla_R S + 64)) by exact LJ.
  assert (SLACK : exists sl, bytes_at bsegs m3c (A + zlen str + 1) sl
                    /\ (- (A + zlen str + 1)) mod 8 <= Z.of_nat (length sl)).
  { exists (skipn (Z.to_nat (32 + zlen str + 1)) jvc).
    rewrite <- (firstn_skipn (Z.to_nat (32 + zlen str + 1)) jvc) in VBc. apply bytes_at_app in VBc as [_ VBc2].
    rewrite length_firstn, LJ' in VBc2. rewrite length_skipn, LJ'.
    match type of VBc2 with bytes_at _ _ ?a _ => replace a with (A + zlen str + 1) in VBc2 by first [clear - A32 AL CE1 CEIL1 CEIL2 DLEN DLO EA EUS EV Edq Elen HPRE HS LCELL LJ' LO0 LOW LSTR Q2 RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 VL2 W0 ZA ZP ZPR ZR; lia | lia] end.
    split; [exact VBc2 |]. pose proof (Z.mod_pos_bound (- (A + zlen str + 1)) 8 ltac:(lia)). first [clear - A32 CE1 CEIL1 CEIL2 DLEN DLO EA EV Edq Elen H HPRE HS LCELL LJ' LO0 LOW LSTR Q2 RB RB1 RB2 S1 S2 S3 S4 S5 SPA VL1 VL2 W0 ZA ZP ZPR ZR; lia | lia]. }
  assert (ROOMs : gz_room r (zlen str)).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  pose proof (CR_PUTS_A r (zlen str) ltac:(lia) ROOMs MOK API) as CC.
  (* gzputs by its A statement at the VLA's sp *)
  rewrite GBIND.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact (GZPUTS r file A str ltac:(lia) ROOMs API
             (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW)). }
  { exact EN3c. }
  { split; [split; [exact GZF3c | reflexivity] |]. split; [exact CSTR |]. split; [reflexivity |].
    split; [rewrite EVu; lia |]. split; [intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN)) |].
    split; [exact SLACK |]. split; [first [clear - EA RB S1 S4 LO0; lia | lia] |]. split; [first [clear - EA RB S1 S5 LSTR HS; lia | lia] |].
    destruct HC3c as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ve3 & ERR3)). exact (ex_intro _ ve3 ERR3). }
  { apply Forall_cons; [| apply Forall_nil]. intros Hn. split.
    - apply (acc_sub bsegs m3c A S A (zlen str + 1) (ACC3 m3c ARc)); lia.
    - right; right; left. rewrite SPp, SP0. unfold STACK_WIN, USTACK_TOP. first [clear - LOW EA RB S1 S4 S5 LSTR HS; lia | lia]. }
  { rewrite EVu. pose proof (STKV FGzputs). unfold FUZZ_STACK_GZ in *. first [clear - EV RB S1 S4 H; lia | lia]. }
  { rewrite EVu, EV, RB. clear - S2. Z.div_mod_to_equations. lia. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact ARc. }
  { unfold call_ok. rewrite EVu, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact STc |]. split; [exact LOW |]. split; [first [clear - EV RB S1 S4; lia | lia] |]. split; [first [clear - EV RB S1 S5; lia | lia] |].
    rewrite EV, RB. clear - S2. Z.div_mod_to_equations. lia. }
  { rewrite EVu, CE1. lia. }
  { rewrite FRSp. exact BF. }
  { rewrite CRp. lia. }
  { rewrite LVp. exact BL. }
  { rewrite PC_PUTS. exact HA7. }
  intros x s' cf' (Σ2 & HA4 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HA4) as (ms4 & (POST & RAF4) & HA4'). clear HA4.
  destruct POST as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & F'' & fc'' & m4 & -> & FRM4 & EN4 & FRAME4 & _ & RES4).
  cbn [ms_mem] in RAF4.
  destruct x as [r' rr]. cbv beta iota.
  cbn [fst snd] in CR2.
  pose proof RES4 as ((RF4 & RNG4 & STEP4 & API4) & SK4 & ERRM4). cbn [fst snd] in RNG4, STEP4, API4, SK4.
  destruct ERRM4 as (ve4 & ERR4).
  assert (ERR4' : exists ve, rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]) by (exists ve4; exact ERR4).
  pose proof errno_below as EBe. unfold SEGTOP_A in EBe.
  pose proof (SK4 (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                     cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as SZ4.
  pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r (r', rr) a0'' (zlen str)
                GZF3c RF4 STEP4) as GZF4. cbn [fst] in GZF4.
  pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r r' (zlen str) GZF3c
                GZF4 STEP4 MOK) as MOK4.
  pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r r' (zlen str) k GZF3c
                GZF4 STEP4 ltac:(lia) ROOM) as HR4.
  destruct RF4 as (A04 & _).
  (* the credit: gzputs' charge within the handle's potential and the table's entry (CR_PUTS_A), its refund covering
     the potential of the handle it returns (HPOT_BACK): the amortized line *)
  pose proof (HPOT_BACK s' m4 file r' GZF4 API4) as BK.
  assert (CR2' : rt_credit RT Σ1 - (hpot r + cr_of FGzputs) + hpot r' <= rt_credit RT Σ2) by lia.
  apply VLA_CLOSE_A. cbv beta. rewrite GRET.
  (* the unpoison: the base back from the cell, then __asan_allocas_unpoison(V, sp1 - 96) at the VLA's sp *)
  pose proof RAF4 as (AR4 & MI4 & ST4). rewrite EVu in ST4.
  assert (AB4 : forall x : word, sp1 - 96 <= bv_unsigned x -> m4 x = m3c x).
  { intros x Hx. apply (L_above _ s s' m3c m4 (wz V) _ x FRAME4); [rewrite EVu; lia | apply errno_out; first [first [clear - AL EA EBe EUS EV EVu HS Hx LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia] | unfold SEGTOP_A, D_defs.ERRNO_A, D_defs.TP_A in *; lia]]. }
  assert (CELL3c : rw_cells bsegs m3c (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3 m3c _ _ CELL3). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply FL; [left; unfold USTACK_TOP; first [clear - AL CE1 CEIL1 CEIL2 EA EUS EV EVu Elen HS Hx LCELL LJ' LO0 LOW LSTR RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 W0; lia | lia] | first [clear - AL CE1 CEIL1 CEIL2 EA EUS EV EVu Elen HS Hx LCELL LJ' LO0 LOW LSTR RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 W0; lia | lia]]. }
  assert (CELL4 : rw_cells bsegs m4 (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3c m4 _ _ CELL3c). intros x Hx. apply AB4. cbn [cells_size csize Nat.add] in Hx.
    lia. }
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf')); [exact mat_stable_true
    | exact (asta_pin RT Σ2 _ _ cf' HA4') | |].
  { intros ms <-. rewrite (ret_pc_even C1_RA4) by (unfold C1_RA4; first [clear - EA EUS EV EVu HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]). eapply c1_ret_puts; [exact CELL4 | first [clear - AL CE1 EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] | first [clear - AL CE1 EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]]. }
  intros c5 HA5.
  assert (COK4 : call_ok RT Σ2 m4 (wz V) lo).
  { unfold call_ok. rewrite EVu, SP2, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact ST4 |]. split; [exact LOW |]. split; [first [clear - EV RB S1 S4; lia | lia] |]. split; [first [clear - EV RB S1 S5; lia | lia] |].
    rewrite EV, RB. clear - S2. Z.div_mod_to_equations. lia. }
  assert (CE2 : rt_ceil RT Σ2 = V) by (rewrite (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1; reflexivity).
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf') c5 HA5).
  2: { destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c5 HA5) as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (AUNPOIS Σ2 (pin (fun _ => True) (cfg_model cf')) (wz C1_RA5) (wz V) gp tp t0'' t1'' t2'' (wz usp) (wz sp1)
             (wz V) (wz (sp1 - 96)) a2'' a3'' a4'' a5'' a6'' a7'' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880))
             (wz (Z.of_nat k)) a0'' (wz A) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v
             t3'' t4'' t5'' t6'' F'' fc'' m4 V (sp1 - 96) lo (pin_mat_stable _ _ mat_stable_true) eq_refl eq_refl
             ltac:(rewrite EV, RB; clear - S2; Z.div_mod_to_equations; lia)
             ltac:(clear - S2; Z.div_mod_to_equations; lia) ltac:(first [clear - CE2 DLO EA EV EVu HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]) ltac:(lia) ltac:(first [clear - AL CE1 EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(rewrite CE2; lia) AR4 MI4 COK4). }
  { intros c0 E. exact E. }
  intros c6 (Σ3 & VSu & LV3 & FRS3 & SP3 & CR3 & AL3 & HA6).
  eexists Σ3, _. split; [exact HA6 |].
  (* the join or the exit *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 (fun _ => True) (cfg_model cf') _
            (fun ms => exists (t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F5 : bvmap 5 word)
                              (m5 : mem),
                 rt_after RT Σ3 (bv_unsigned (wz V)) lo m4 m5
                 /\ rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) m4 m5
                 /\ ms = (if rr <? 0
                          then MS (mkR (wz C1_RA5) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) v a1' a2' a3' a4'
                                       a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz rr)
                                       (wz A) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz (-1)) s11v
                                       t3' t4' t5' t6') F5 (wz loopP_exit) fc'' None m5 (seg_rom bsegs)
                          else MS (mkR (wz C1_RA5) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) v a1' a2' a3' a4'
                                       a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz rr)
                                       (wz A) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v
                                       t3' t4' t5' t6') F5 (wz loopP_join) fc'' None m5 (seg_rom bsegs))));
    [exact mat_stable_true | exact HA6 | |].
  { intros ms (v & m5 & RET & RAF5 & RP5).
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F5 & ->).
    rewrite (ret_pc_even C1_RA5) by (unfold C1_RA5; first [clear - EA EUS EV EVu HS LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
    rewrite A04, gzw_wz.
    (* on the both image the stretch after the unpoison reads no frame cell (asan reloaded the handle) *)
    eapply evt_mono; [eapply c1_ret_unpoison; [first [clear - AL CE1 EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] | first [clear - AL CE1 EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] | exact RNG4] |].
    intros ms' E. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F5, m5.
    split; [exact RAF5 |]. split; [exact RP5 | symmetry; exact E]. }
  intros c8 Hc8.
  destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (u0 & u1 & u2 & v & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3
              & u4 & u5 & u6 & F5 & m5 & RAF5 & RP5 & ->) & Hc8'). clear Hc8.
  cbn [fst snd] in EN4.
  (* the world at the join: the call's footprint errno (zlib 1.4), its cell back in the post: c1_world_postE *)
  assert (ARR4 : GzReadContracts.rd_arr bsegs m4 A 0).
  { exists (@nil byte). split; [reflexivity |].
    split; (split; [first [clear - A32 CEIL1 CEIL2 EA EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SPA W0; lia | lia] | split; [cbn [length]; first [clear - A32 CEIL1 CEIL2 EA EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SPA W0; lia | lia] | intros i Hi; cbn [length] in Hi; lia]]). }
  pose proof (c1_world_postE (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest S 0 (sp1 - 4192)
                m3c Σ1 s' m4 Σ2 r' m5 Σ3 FGzputs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(first [clear - AL CE1 DLO EA EUS EV HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ZPR HW VSp LVp FRSp SPp CRp FR3c
                HC3c VLA3c CE1 AGc EN4 FRAME4 ERR4' RAF4 FRS2 CR2' SP2 VS2 LV2 GZF4 MOK4 API4 SZ4 ARR4 VSu LV3 FRS3 SP3 CR3
                RAF5 RP5) as HW'.
  replace (Datatypes.S (1 - k)) with (2 - k)%nat in HW' by first [clear - EA EV HK HS LO0 LOW RB RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia].
  cbn [fst snd].
  revert Hc8'. destruct (rr <? 0); intros Hc8'.
  - eapply join_stopA; [exact HW' | exact FRM4 | exact HR4 | exact (asta_true RT Σ3 _ _ _ Hc8')].
  - eapply join_afterA; [exact HW' | exact FRM4 | exact HR4 | exact (asta_true RT Σ3 _ _ _ Hc8')].
Qed.

(** Case 1, gzputs(file, cell): the cell's size [S] the operand byte's low four bits plus 1, or 8 with no byte left;
    the cell a zero-filled VLA (harness patch 03) holding the input's next bytes and the harness's NUL. *)
Lemma case1A : case_stmtA 1.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 1)) with (wz 0x86c00) in HA.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & _ & STK & _ & _ & _ & _ & _ & LOW & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  cbn [calls_of].
  destruct d' as [|e d2].
  - (* no byte left: 8 *)
    cbn [dec_op_body size16_or8 byte_map fst snd].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    change (b :: []) with ([b] ++ []) in HW.
    eapply (c1_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] [] 8 ra t0 t1 t2 a2
              (wz 2147450880) a4 a5 a6 a7 (wz (zlen [b])) s6v (wz dp) s11v t3 t4 t5 t6 F fc PMc _ cf HK ltac:(lia)
              ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [exact (c1_dec_0 sp1 usp f dp (Z.of_nat k) b ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
                               t3 t4 t5 t6 F fc m) |].
    intros ms <-. exists a0, a1. reflexivity.
  - (* the byte e: the cell's size (e & 15) + 1 *)
    cbn [dec_op_body size16_or8 byte_map fst snd].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (SR : 1 <= Z.land e 15 + 1 <= 16).
    { assert (EL : Z.land e 15 = e mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      pose proof (Z.mod_pos_bound e 16 ltac:(lia)). lia. }
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    change (b :: e :: d2) with ([b; e] ++ d2) in HW.
    eapply (c1_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] d2 (Z.land e 15 + 1) ra t0 t1
              t2 a2 (wz 2147450880) a4 a5 a6 a7 (wz (zlen (b :: e :: d2))) s6v (wz dp) s11v t3 t4 t5 t6 F fc PMc _ cf HK SR
              ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [eapply (c1_dec_e lo usp sp1 f dp (Z.of_nat k) b e d2 bsh); first [eassumption | lia] |].
    intros ms (a0' & a1' & ->). exists a0', a1'. reflexivity.
Qed.

End Case1.
