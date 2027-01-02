(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import FpWiden.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessKitEB HarnessWalkS HarnessFStoreB HarnessCase11W.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAH Require Import F32WidenA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessCase11Pre.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The harness's four gzprintf formats in rodata (formats[4][4], the same address in the patched link). *)
Lemma fmt_d_atA : IcptSnB.fmt_atA bsegs FMT_D_A FMT_D.
Proof.
  split; [apply ro_bytes_b_sound; vm_compute; reflexivity|].
  split; [unfold FMT_D; repeat constructor; lia|].
  split; [unfold FMT_D_A, GzPrintf.FMT_LO; lia|].
  split; [unfold FMT_D_A, FMT_D, GzPrintf.FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_f_atA : IcptSnB.fmt_atA bsegs FMT_F_A FMT_F.
Proof.
  split; [apply ro_bytes_b_sound; vm_compute; reflexivity|].
  split; [unfold FMT_F; repeat constructor; lia|].
  split; [unfold FMT_F_A, GzPrintf.FMT_LO; lia|].
  split; [unfold FMT_F_A, FMT_F, GzPrintf.FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_c_atA : IcptSnB.fmt_atA bsegs FMT_C_A FMT_C.
Proof.
  split; [apply ro_bytes_b_sound; vm_compute; reflexivity|].
  split; [unfold FMT_C; repeat constructor; lia|].
  split; [unfold FMT_C_A, GzPrintf.FMT_LO; lia|].
  split; [unfold FMT_C_A, FMT_C, GzPrintf.FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

Lemma fmt_s_atA : IcptSnB.fmt_atA bsegs FMT_S_A FMT_S.
Proof.
  split; [apply ro_bytes_b_sound; vm_compute; reflexivity|].
  split; [unfold FMT_S; repeat constructor; lia|].
  split; [unfold FMT_S_A, GzPrintf.FMT_LO; lia|].
  split; [unfold FMT_S_A, FMT_S, GzPrintf.FMT_HI, zlen; cbn [length]; lia|]. vm_compute. reflexivity.
Qed.

(** The harness's five gzprintf calls are vsnprintf's five shapes on the ASan side ([IcptSnB.vsn_shapeA]). *)
Lemma vsh_dA : forall v, IcptSnB.vsn_shapeA FMT_D [GaInt v].
Proof. intros v. left. split; [left; reflexivity | exists v; reflexivity]. Qed.
Lemma vsh_cA : forall v, IcptSnB.vsn_shapeA FMT_C [GaInt v].
Proof. intros v. left. split; [right; reflexivity | exists v; reflexivity]. Qed.
Lemma vsh_sA : forall s, IcptSnB.vsn_shapeA FMT_S [GaStr s].
Proof. intros s. right; right; left. split; [reflexivity | exists s; reflexivity]. Qed.
Lemma vsh_fA : forall b, 0 <= b < 2 ^ 32 -> IcptSnB.vsn_shapeA FMT_F [GaDouble (f32_to_f64 b)].
Proof.
  intros b Hb. right; left. split; [reflexivity|]. exists RNE, b. rewrite (convert_f32_to_f64 RNE b Hb). reflexivity.
Qed.
Lemma vsh_textA : forall fmt, Forall (fun c => 0 < c < 256 /\ c <> 37) fmt -> IcptSnB.vsn_shapeA fmt [].
Proof.
  intros fmt H. right; right; right. split; [| reflexivity]. eapply Forall_impl; [| exact H]. intros c [_ Hc]. exact Hc.
Qed.

(** 11/0's int: [s32] of the little-endian word is an int, with the same low 32 bits. *)
Lemma s32_modA : forall v, 0 <= v < 2 ^ 32 -> in_int (s32 v) /\ s32 v mod 2 ^ 32 = v.
Proof.
  intros v Hv. unfold in_int, s32. destruct (Z.ltb_spec v 2147483648).
  - split; [lia|]. apply Z.mod_small. lia.
  - split; [lia|]. replace (v - 4294967296) with (v + (-1) * 2 ^ 32) by (pow_lits; lia).
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

(** 11/1's patched load: its low 32 bits are the little-endian word. *)
Lemma le32d_mod : forall x0 x1 x2 x3, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bv_unsigned (Z_to_bv 64 (le32d x0 x1 x2 x3)) mod 2 ^ 32 = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3.
Proof.
  intros x0 x1 x2 x3 H0 H1 H2 H3. unfold le32d.
  repeat first [rewrite mod32_wzA | rewrite mod32_lorA | rewrite mod32_land64].
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (Z.mod_small (x3 * 2 ^ 24)), (Z.mod_small (x2 * 2 ^ 16)), (Z.mod_small (x1 * 2 ^ 8)), (Z.mod_small x0)
    by (pow_lits; lia).
  rewrite (lor_mul_addA x1 x0 8) by (pow_lits; lia).
  rewrite (lor_mul_addA x3 (x2 * 2 ^ 16) 24) by (pow_lits; lia).
  replace (x3 * 2 ^ 24 + x2 * 2 ^ 16) with ((x3 * 2 ^ 8 + x2) * 2 ^ 16) by (pow_lits; lia).
  rewrite (lor_mul_addA (x3 * 2 ^ 8 + x2) (x1 * 2 ^ 8 + x0) 16) by (pow_lits; lia).
  pow_lits. lia.
Qed.

Lemma c11_dbl_bits : forall x0 x1 x2 x3, 0 <= x0 < 256 -> 0 <= x1 < 256 -> 0 <= x2 < 256 -> 0 <= x3 < 256 ->
  bv_unsigned (c11_dbl x0 x1 x2 x3) = f32_to_f64 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3).
Proof.
  intros x0 x1 x2 x3 H0 H1 H2 H3. unfold c11_dbl, fcvt_d_s. rewrite OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib.FP.unbox_nan_box.
  rewrite bv_extract_unsigned, Z.shiftr_0_r, le_bytes_to_word_le4.
  unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32. rewrite Z.mod_mod by lia.
  rewrite (le32d_mod x0 x1 x2 x3) by lia.
  destruct (widen_range RNE (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3)) as [WR _].
  rewrite unsigned_lit by exact WR.
  apply convert_f32_to_f64. pow_lits. lia.
Qed.

Section Case11S.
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
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.
(** Every env lets its writes through (the instance's [gA_wr_env]; plain HarnessCase's [L_wr_env]). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** The write side's credit terms (GzAW/GzCreditA), which gzprintf's charge and refund read. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
(** gzprintf's entry at the instance's table, and its A statement (the refund form). *)
Hypothesis PC_PRINTF : pc_of FGzprintf = HW_GZPRINTF.
Hypothesis GZPRINTF : gzprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis CR_PRINTF_A : forall (f : option G) (n : Z), 0 <= n <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> mode_ok f -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) f + (crC + crK) * n + 1 + 2 * cr_of FGz_error <= hpot f + cr_of FGzprintf.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo crC crK crphi f.

(** The five texts the harness's gzprintf calls make exist and are at most 80 bytes (plain HarnessCase11's
    [pf_some], the same text: MRowsInst's [pf80] with its texts' existence, a fact of the model alone). *)
Definition pf_someA : Prop :=
  (forall v, in_int v -> exists out, gvsnprintf gops FMT_D [GaInt v] = Some out /\ zlen out <= GzPrintf.SN_TEXT_MAX)
  /\ (forall b, 0 <= b < 2 ^ 32 ->
        exists out, gvsnprintf gops FMT_F [GaDouble (f32_to_f64 b)] = Some out /\ zlen out <= GzPrintf.SN_TEXT_MAX)
  /\ (forall c, 0 <= c < 256 ->
        exists out, gvsnprintf gops FMT_C [GaInt c] = Some out /\ zlen out <= GzPrintf.SN_TEXT_MAX)
  /\ (forall s, zlen s <= 16 -> Forall (fun c => 0 < c < 256) s ->
        exists out, gvsnprintf gops FMT_S [GaStr s] = Some out /\ zlen out <= GzPrintf.SN_TEXT_MAX)
  /\ (forall s, zlen s <= 16 -> Forall (fun c => 0 <= c < 256) s ->
        exists out, gvsnprintf gops (upto_nul (no_percent s)) [] = Some out /\ zlen out <= GzPrintf.SN_TEXT_MAX).

Hypothesis PFS_A : pf_someA.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation hw_fstoreA :=
  (hw_fstoreA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS PUSH LAWK ZRDK ZRIK).

(** gzprintf(file, Fm, w) from its entry (the format static, one scalar argument), its result dropped: the join. *)
Lemma c11_callA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (Fm : Z) (fmt : list Z) (args : list gz_arg) (out : list Z)
    (t0 t1 t2 w a3 a4 a5 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> 0 < zlen (pre ++ rest) ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz Fm) w a3 a4 a5 a6 a7
           (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pre)) s9v
           s10v s11v t3 t4 t5 t6 F fc HW_GZPRINTF m)) cf ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_atA bsegs Fm fmt -> FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 ->
  GzPrintf.vargs_ok bsegs m (sp1 - 96) [w; a3; a4; a5; a6; a7] args ->
  IcptSnB.str_bufs [w; a3; a4; a5; a6; a7] args = [] ->
  implMA bsegs node nstep obsF
    (gbind gops (gzprintf gops gfuel r fmt args) (fun x => let (f0, _) := x in gret gops (f0, false))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf.
Proof.
  intros until cf. intros HK ZPR HW FRM ROOM FDO MST HA HGV VSH HOUT HFMT FLO FHI HVA HSB.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh s m Σ r file dp (pre ++ rest) FGzprintf ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & _ & STK & _).
  pose proof STK as (LO0 & _ & _). pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC0 & _). destruct HC0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (ROOMS : gz_room r GzPrintf.SN_TEXT_MAX).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. unfold GzPrintf.SN_TEXT_MAX. lia. }
  assert (WRF : wr_okf wr_ok s r) by (intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN))).
  assert (ZO : 0 <= zlen out) by (unfold zlen; lia).
  rewrite GBIND.
  eapply (call_branchEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
            cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
            HPOT0 FGzprintf (cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) r + (crC + crK) * zlen out + 1 + 2 * cr_of FGz_error)
            (fun x => cr_backo crC crK crphi (fst x))
            (gzprintf gops gfuel r fmt args) _ fst (fun _ => false) _ _ _ GzPrintf.SN_TEXT_MAX k fs c s0st m00 Σ0 lo usp gp tp rsav sp1
            f vsh s m Σ r file dp pre rest C11_RA s5v s6v s9v s10v s11v F fc PMc _ cf HK ZPR HW FRM ROOM FDO MST HA
            (GZPRINTF r file Fm fmt args [w; a3; a4; a5; a6; a7] out HGV VSH HOUT ROOMS API)
            (CR_PRINTF_A r (zlen out) ltac:(lia) ROOMS MOK API)).
  - exact (fun GZ _ x s' m' a0' H =>
             res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r
               GzPrintf.SN_TEXT_MAX x a0' GZ (proj1 H)). - exact (fun x s' m' a0' H => proj2 (proj2 H)).
  - intros x s' m' a0' (H & _).
    destruct (res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r
                GzPrintf.SN_TEXT_MAX x a0' GZF H) as (GZ' & _ & API').
    exact (HPOT_BACK s' m' file (fst x) GZ' API').
  - intros x s' m' a0' (_ & SK & _) SZ. exact (SK SZ).
  - unfold GzPrintf.SN_TEXT_MAX. lia.
  - intros [f0 r0]. apply GRET.
  - apply evt_done. exists t0, t1, t2, (wz Fm), w, a3, a4, a5, a6, a7, t3, t4, t5, t6.
    split; [unfold entry_st; rewrite PC_PRINTF; reflexivity |].
    split.
    + split; [split; [exact GZF | reflexivity] |]. rewrite EUS.
      split; [left; exact HFMT |]. split; [reflexivity |]. split; [reflexivity |].
      split; [exact HVA | exact (c11_pre_static (sp1 - 96) Fm fmt args [w; a3; a4; a5; a6; a7] _ FLO FHI HSB (conj WRF ERRC0))].
    + rewrite HSB. apply Forall_cons; [| apply Forall_nil]. intros _.
      pose proof (af_acc_lits RT AF Σ m AR) as L. rewrite Forall_forall in L.
      pose proof (L (0x21060, 16) ltac:(unfold ACC_LITS; repeat (first [left; reflexivity | right]))) as L0.
      cbn [fst snd] in L0. unfold FMT_D_A in FLO, FHI.
      split; [apply (acc_sub bsegs m 0x21060 16 Fm (zlen fmt + 1) L0); lia |].
      right; right; right. unfold SEGTOP_A. lia.
  - apply bv_eq; vm_compute; reflexivity.
  - intros; cbv beta iota; apply c11_ret.
Qed.

(** A walk that keeps the memory from the case's start to gzprintf's entry, then [c11_callA]. *)
Lemma c11_walk_callA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (Fm : Z) (fmt : list Z) (args : list gz_arg) (out : list Z)
    (t0 t1 t2 w a4 a5 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (ms0 : machine_state) (cf : config),
  (k <= 1)%nat -> 0 < zlen (pre ++ rest) ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc -> ASTA RT Σ PMc (eq ms0) cf ->
  evt bsegs (fun ms => exists a3 : word,
      ms = entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz Fm) w a3 a4 a5 a6 a7
             (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pre)) s9v
             s10v s11v t3 t4 t5 t6 F fc HW_GZPRINTF m) ms0 ->
  gvsnprintf gops fmt args = Some out -> IcptSnB.vsn_shapeA fmt args -> zlen out <= GzPrintf.SN_TEXT_MAX ->
  IcptSnB.fmt_atA bsegs Fm fmt -> FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 ->
  (forall a3, GzPrintf.vargs_ok bsegs m (sp1 - 96) [w; a3; a4; a5; a6; a7] args) ->
  (forall a3, IcptSnB.str_bufs [w; a3; a4; a5; a6; a7] args = []) ->
  implMA bsegs node nstep obsF
    (gbind gops (gzprintf gops gfuel r fmt args) (fun x => let (f0, _) := x in gret gops (f0, false))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf.
Proof.
  intros until cf. intros HK ZPR HW FRM ROOM FDO MST HA WALK HGV VSH HOUT HFMT FLO FHI HVA HSB.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA)
    | intros ms <-; exact WALK |].
  intros c1 HA1.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (a3 & ->) & HA1'). clear HA1.
  exact (c11_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp pre rest Fm fmt args out
           t0 t1 t2 w a3 a4 a5 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 F fc (pin PMc (cfg_model cf)) c1 HK ZPR HW FRM ROOM
           (pin_fdfs_only PMc (cfg_model cf) FDO) (pin_mat_stable PMc (cfg_model cf) MST) HA1' HGV VSH HOUT HFMT FLO FHI
           (HVA a3) (HSB a3)).
Qed.

(** From the case's target with the selector byte [e] to 0x86994 ([c11_sel_st]), from the world's input facts (the
    UBSan pointer check on the byte's address is walked in [c11_dec_e]; its bounds come from the world). *)
Lemma c11_selA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b e : Z) (d1 : list Z) (ra gp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: e :: d1) ->
  evt bsegs (fun ms => exists a2' : word,
      ms = c11_sel_st sp1 usp f (Z.of_nat k) dp (zlen d1) e ra gp tp t0 t1 t2 a2' a4 a5 a6 a7
             (wz (zlen (b :: e :: d1))) s6v s10v s11v t3 t4 t5 t6 F fc m)
    (byte_case_st 0x86944 sp1 usp f dp (Z.of_nat k) b (e :: d1) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
       t3 t4 t5 t6 F fc m).
Proof.
  intros until fc. intros HW.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & _ & _ & _ & S4 & S5
                    & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & LOW & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
  assert (Z1 : 0 < zlen (b :: e :: d1)) by (unfold zlen; cbn [length]; lia).
  destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
  pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: d1)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
  change (Z.of_nat 1) with 1 in BY.
  exact (c11_dec_e lo usp sp1 f dp (Z.of_nat k) b e d1 bsh ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4
           t5 t6 F fc m ER DPOS DLO ltac:(lia) ltac:(lia) BY SHB0 SHOK MI).
Qed.

(** No selector byte: 11/1's default, gzprintf(file, "%f", 1.0). *)
Lemma c11_noneA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b : Z) (ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp [b] -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (byte_case_st 0x86944 sp1 usp f dp (Z.of_nat k) b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5
                       a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m)) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gzprintf gops gfuel r FMT_F [GaDouble (f32_to_f64 F32_ONE)])
       (fun x => let (f0, _) := x in gret gops (f0, false))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen [b]) []) cf.
Proof.
  intros until cf. intros HK HW FRM ROOM FDO MST HA.
  pose proof PFS_A as (_ & PFF & _).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _).
  pose proof STK as (LO0 & _ & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (PFF F32_ONE ltac:(unfold F32_ONE; lia)) as (out & HO & HL).
  change [b] with ([b] ++ []) in HW.
  eapply (c11_walk_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] [] FMT_F_A FMT_F
            [GaDouble (f32_to_f64 F32_ONE)] out t0 t1 t2 (wz D_ONE) a4 a5 a6 a7 (wz (zlen [b])) s6v (wz dp) s10v s11v
            t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK ltac:(unfold zlen; cbn [app length]; lia) HW FRM
            ROOM FDO MST HA).
  - eapply evt_mono; [exact (c11_dec_0 sp1 usp f dp (Z.of_nat k) b (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2
                               a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m HF MI ltac:(lia) ltac:(lia)) |].
    intros ms <-. exists (wz 2147450880). reflexivity.
  - exact HO.
  - exact (vsh_fA F32_ONE ltac:(unfold F32_ONE; lia)).
  - exact HL.
  - exact fmt_f_atA.
  - unfold FMT_D_A, FMT_F_A. lia.
  - unfold FMT_D_A, FMT_F_A, FMT_F, zlen. cbn [length]. lia.
  - intros a3'. cbn [GzPrintf.vargs_ok GzPrintf.varg_ok]. split; [| exact I].
    rewrite f32_one_bits. unfold D_ONE. apply unsigned_lit. lia.
  - intros a3'. reflexivity.
Qed.

(** 11/0, "%d": the next four bytes as a little-endian int, or 1 with fewer left. *)
Lemma c11_0A : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b e : Z) (d1 : list Z) (ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> e mod 5 = 0 ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: e :: d1) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (byte_case_st 0x86944 sp1 usp f dp (Z.of_nat k) b (e :: d1) ra gp tp t0 t1 t2 a0 a1 a2
                       a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m)) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gzprintf gops gfuel r FMT_D [GaInt (if 4 <=? zlen d1 then s32 (le32 d1) else 1)])
       (fun x => let (f0, _) := x in gret gops (f0, false))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen [b; e]) d1) cf.
Proof.
  intros until cf. intros HK HM HW FRM ROOM FDO MST HA.
  pose proof PFS_A as (PFD & _).
  pose proof (c11_selA k fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp b e d1 ra gp t0 t1 t2 a0 a1 a2 a4
                a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc HW) as SEL.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _).
  pose proof STK as (LO0 & _ & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & HW8) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZLA : zlen (b :: e :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
  change (b :: e :: d1) with ([b; e] ++ d1) in HW.
  assert (ZPR : 0 < zlen ([b; e] ++ d1)) by (unfold zlen; cbn [app length]; lia).
  destruct (Z_lt_le_dec (zlen d1) 4) as [Z4 | Z4].
  - (* fewer than four bytes left: 1 *)
    replace (4 <=? zlen d1) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (PFD 1 ltac:(unfold in_int; lia)) as (out & HO & HL).
    eapply (c11_walk_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] d1 FMT_D_A FMT_D
              [GaInt 1] out t0 t1 t2 (wz 1) a4 a5 a6 a7 (wz (zlen (b :: e :: d1))) s6v (wz dp) s10v s11v t3 t4 t5 t6
              (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK ZPR HW FRM ROOM FDO MST HA).
    + eapply evt_cut; [exact SEL |]. intros ms (a2' & ->).
      eapply evt_mono; [exact (c11_w0_def usp sp1 f dp (Z.of_nat k) e (zlen d1) (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a2'
                                 a4 a5 a6 a7 (wz (zlen (b :: e :: d1))) s6v s10v s11v t3 t4 t5 t6 F fc m HM HF MI ltac:(lia)
                                 ltac:(lia) ltac:(lia)) |].
      intros ms <-. exists (wz 2147450880). reflexivity.
    + exact HO.
    + apply vsh_dA.
    + exact HL.
    + exact fmt_d_atA.
    + lia.
    + unfold FMT_D_A, FMT_D, zlen. cbn [length]. lia.
    + intros a3'. cbn [GzPrintf.vargs_ok GzPrintf.varg_ok].
      split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
    + intros a3'. reflexivity.
  - (* four bytes: the little-endian int *)
    destruct d1 as [|x0 [|x1 [|x2 [|x3 d5]]]]; try (exfalso; unfold zlen in Z4; cbn [length] in Z4; lia).
    pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as XR.
    pose proof (Forall_inv XR) as X0. pose proof (Forall_inv (Forall_inv_tail XR)) as X1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail XR))) as X2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail XR)))) as X3.
    cbv beta in X0, X1, X2, X3.
    assert (Z1 : 0 < zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5)) by lia.
    destruct (ACC Z1 2 ltac:(lia)) as (b0 & SH0 & SK0).
    destruct (ACC Z1 5 ltac:(lia)) as (b3 & SH3 & SK3).
    assert (BY4 : bytes_at bsegs m (dp + 2) [Z_to_bv 8 x0; Z_to_bv 8 x1; Z_to_bv 8 x2; Z_to_bv 8 x3]).
    { replace (gz_bytes (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))
        with ([Z_to_bv 8 b; Z_to_bv 8 e] ++ [Z_to_bv 8 x0; Z_to_bv 8 x1; Z_to_bv 8 x2; Z_to_bv 8 x3] ++ gz_bytes d5)
        in DATA by reflexivity.
      apply bytes_at_app in DATA. destruct DATA as [_ DATA]. apply bytes_at_app in DATA. destruct DATA as [DATA _].
      exact DATA. }
    replace (4 <=? zlen (x0 :: x1 :: x2 :: x3 :: d5)) with true by (symmetry; apply Z.leb_le; lia).
    assert (LE : le32 (x0 :: x1 :: x2 :: x3 :: d5) = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) by reflexivity.
    rewrite LE.
    destruct (s32_modA (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) ltac:(pow_lits; lia)) as [II IM].
    destruct (PFD _ II) as (out & HO & HL).
    eapply (c11_walk_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e]
              (x0 :: x1 :: x2 :: x3 :: d5) FMT_D_A FMT_D [GaInt (s32 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))]
              out t0 t1 t2 (wz (le32w x0 x1 x2 x3)) a4 a5 a6 a7 (wz (zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))) s6v
              (wz dp) s10v s11v t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK ZPR HW FRM ROOM FDO MST HA).
    + eapply evt_cut; [exact SEL |]. intros ms (a2' & ->).
      exact (c11_w0_ld usp sp1 f dp (Z.of_nat k) e (zlen (x0 :: x1 :: x2 :: x3 :: d5)) x0 x1 x2 x3 b0 b3 (wz file) w8 j0 j16
               j1 ra gp tp t0 t1 t2 a2' a4 a5 a6 a7 (wz (zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))) s6v s10v s11v
               t3 t4 t5 t6 F fc m HM HF MI ltac:(lia) ltac:(lia) ltac:(lia) DPOS ltac:(lia) X0 X1 X2 X3 BY4 SH0 SK0 SH3 SK3).
    + exact HO.
    + apply vsh_dA.
    + exact HL.
    + exact fmt_d_atA.
    + lia.
    + unfold FMT_D_A, FMT_D, zlen. cbn [length]. lia.
    + intros a3'. cbn [GzPrintf.vargs_ok GzPrintf.varg_ok].
      split; [split; [exact II | rewrite IM; apply le32w_mod; lia] | exact I].
    + intros a3'. reflexivity.
Qed.

Lemma c11_1A : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b e : Z) (d1 : list Z) (ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> e mod 5 = 1 ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: e :: d1) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (byte_case_st 0x86944 sp1 usp f dp (Z.of_nat k) b (e :: d1) ra gp tp t0 t1 t2 a0 a1 a2
                       a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m)) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gzprintf gops gfuel r FMT_F [GaDouble (f32_to_f64 (if 4 <=? zlen d1 then le32 d1 else F32_ONE))])
       (fun x => let (f0, _) := x in gret gops (f0, false))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen [b; e]) d1) cf.
Proof.
  intros until cf. intros HK HM HW FRM ROOM FDO MST HA.
  pose proof PFS_A as (_ & PFF & _).
  pose proof (c11_selA k fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp b e d1 ra gp t0 t1 t2 a0 a1 a2 a4
                a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc HW) as SEL.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _).
  pose proof STK as (LO0 & _ & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & HW8) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZLA : zlen (b :: e :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
  change (b :: e :: d1) with ([b; e] ++ d1) in HW.
  assert (ZPR : 0 < zlen ([b; e] ++ d1)) by (unfold zlen; cbn [app length]; lia).
  destruct (Z_lt_le_dec (zlen d1) 4) as [Z4 | Z4].
  - (* fewer than four bytes left: 1.0 *)
    replace (4 <=? zlen d1) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (PFF F32_ONE ltac:(unfold F32_ONE; lia)) as (out & HO & HL).
    eapply (c11_walk_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] d1 FMT_F_A FMT_F
              [GaDouble (f32_to_f64 F32_ONE)] out t0 t1 t2 (wz D_ONE) a4 a5 a6 a7 (wz (zlen (b :: e :: d1))) s6v (wz dp)
              s10v s11v t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK ZPR HW FRM ROOM FDO MST HA).
    + eapply evt_cut; [exact SEL |]. intros ms (a2' & ->).
      eapply evt_mono; [exact (c11_w1_def usp sp1 f dp (Z.of_nat k) e (zlen d1) (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a2'
                                 a4 a5 a6 a7 (wz (zlen (b :: e :: d1))) s6v s10v s11v t3 t4 t5 t6 F fc m HM HF MI ltac:(lia)
                                 ltac:(lia) ltac:(lia)) |].
      intros ms <-. exists (wz 2147450880). reflexivity.
    + exact HO.
    + exact (vsh_fA F32_ONE ltac:(unfold F32_ONE; lia)).
    + exact HL.
    + exact fmt_f_atA.
    + unfold FMT_D_A, FMT_F_A. lia.
    + unfold FMT_D_A, FMT_F_A, FMT_F, zlen. cbn [length]. lia.
    + intros a3'. cbn [GzPrintf.vargs_ok GzPrintf.varg_ok]. split; [| exact I].
      rewrite f32_one_bits. unfold D_ONE. apply unsigned_lit. lia.
    + intros a3'. reflexivity.
  -
    destruct d1 as [|x0 [|x1 [|x2 [|x3 d5]]]]; try (exfalso; unfold zlen in Z4; cbn [length] in Z4; lia).
    pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as XR.
    pose proof (Forall_inv XR) as X0. pose proof (Forall_inv (Forall_inv_tail XR)) as X1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail XR))) as X2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail XR)))) as X3.
    cbv beta in X0, X1, X2, X3.
    assert (Z1 : 0 < zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5)) by lia.
    destruct (ACC Z1 2 ltac:(lia)) as (b0 & SH0 & SK0).
    destruct (ACC Z1 5 ltac:(lia)) as (b3 & SH3 & SK3).
    assert (BY4 : bytes_at bsegs m (dp + 2) [Z_to_bv 8 x0; Z_to_bv 8 x1; Z_to_bv 8 x2; Z_to_bv 8 x3]).
    { replace (gz_bytes (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))
        with ([Z_to_bv 8 b; Z_to_bv 8 e] ++ [Z_to_bv 8 x0; Z_to_bv 8 x1; Z_to_bv 8 x2; Z_to_bv 8 x3] ++ gz_bytes d5)
        in DATA by reflexivity.
      apply bytes_at_app in DATA. destruct DATA as [_ DATA]. apply bytes_at_app in DATA. destruct DATA as [DATA _].
      exact DATA. }
    replace (4 <=? zlen (x0 :: x1 :: x2 :: x3 :: d5)) with true by (symmetry; apply Z.leb_le; lia).
    assert (LE : le32 (x0 :: x1 :: x2 :: x3 :: d5) = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) by reflexivity.
    rewrite LE.
    assert (FB : 0 <= x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 < 2 ^ 32) by (pow_lits; lia).
    destruct (PFF _ FB) as (out & HO & HL).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
              (fun ms => exists (m0 : mem) (fc' : bv 32) (a3' : word),
                   ms = entry_st (wz C11_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz FMT_F_A)
                          (c11_dbl x0 x1 x2 x3) a3' a4 a5 a6 a7 (wz (zlen (x0 :: x1 :: x2 :: x3 :: d5)))
                          (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                          (wz (zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))) s6v (wz JT_P) (wz (dp + 2)) (wz dp)
                          s10v s11v t3 t4 t5 t6 (bvmap_set 15 (c11_dbl x0 x1 x2 x3) F) fc'
                          HW_GZPRINTF m0
                   /\ frm0 fc' /\ munch [(sp1 + 88, sp1 + 92)] m m0 /\ wmono bsegs m m0 /\ mem_inv bsegs m0
                   /\ rw_cells bsegs m0 sp1 [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f);
                                            C8 (wz f); C8 (wz (f + 64)); C8 (wz (f + 32)); C8 (wz file);
                                            C8 (wz 2147450880);
                                            C4 (wz (le32d x0 x1 x2 x3)); CB 28 (firstn 28 (skipn 4 j1)); C8 (wz f)]));
      [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
    { intros ms <-. eapply evt_cut; [exact SEL |]. intros ms1 (a2' & ->).
      exact (c11_w1_ld usp sp1 f dp (Z.of_nat k) e (zlen (x0 :: x1 :: x2 :: x3 :: d5)) x0 x1 x2 x3 b0 b3 (wz file) w8 j0 j16
               j1 ra gp tp t0 t1 t2 a2' a4 a5 a6 a7 (wz (zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))) s6v s10v s11v
               t3 t4 t5 t6 F fc m HM HF MI FRM ltac:(lia) ltac:(lia) ltac:(lia) DPOS ltac:(lia) X0 X1 X2 X3 BY4 SH0 SK0 SH3 SK3). }
    intros c1 HA1.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m0 & fc' & a3' & -> & FRM' & MU & WM & MI0 & FR0) & HA1').
    clear HA1.
    pose proof (c11_frame_cells m0 sp1 f (wz file) w8 (wz (le32d x0 x1 x2 x3)) j0 j16 (firstn 28 (skipn 4 j1)) FR0)
      as HF0.
    assert (MU' : munch [(sp1 + 88, sp1 + 88 + 4)] m m0) by (replace (sp1 + 88 + 4) with (sp1 + 92) by lia; exact MU).
    (* the world across the store: HarnessFStoreB's hw_fstoreA; its fact about the frame's cell at sp1 + 8 is the
       case's own (HW8, hcellsP's conjunct) *)
    pose proof (hw_fstoreA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp _ m0 (sp1 + 88) 4 w8 j0 j16
                  (le4 (wz (le32d x0 x1 x2 x3)) ++ firstn 28 (skipn 4 j1)) HW ltac:(lia) MU' WM MI0 HF0 HW8) as HW0.
    eapply (c11_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m0 Σ r file dp [b; e]
              (x0 :: x1 :: x2 :: x3 :: d5) FMT_F_A FMT_F [GaDouble (f32_to_f64 (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3))]
              out t0 t1 t2 (c11_dbl x0 x1 x2 x3) a3' a4 a5 a6 a7 (wz (zlen (b :: e :: x0 :: x1 :: x2 :: x3 :: d5))) s6v
              (wz dp) s10v s11v t3 t4 t5 t6 (bvmap_set 15 (c11_dbl x0 x1 x2 x3) F) fc' (pin PMc (cfg_model cf)) c1 HK ZPR
              HW0 FRM'
              ROOM (pin_fdfs_only PMc (cfg_model cf) FDO) (pin_mat_stable PMc (cfg_model cf) MST) HA1' HO (vsh_fA _ FB)
              HL fmt_f_atA).
    + unfold FMT_D_A, FMT_F_A. lia.
    + unfold FMT_D_A, FMT_F_A, FMT_F, zlen. cbn [length]. lia.
    + cbn [GzPrintf.vargs_ok GzPrintf.varg_ok]. split; [apply c11_dbl_bits; lia | exact I].
    + reflexivity.
Qed.

(** 11/2, "%c": the next byte, or 1 with none left. *)
Lemma c11_2A : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b e : Z) (d1 : list Z) (ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> e mod 5 = 2 ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: e :: d1) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (byte_case_st 0x86944 sp1 usp f dp (Z.of_nat k) b (e :: d1) ra gp tp t0 t1 t2 a0 a1 a2
                       a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m)) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gzprintf gops gfuel r FMT_C [GaInt (if 1 <=? zlen d1 then nth 0 d1 0 else 1)])
       (fun x => let (f0, _) := x in gret gops (f0, false))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen [b; e]) d1) cf.
Proof.
  intros until cf. intros HK HM HW FRM ROOM FDO MST HA.
  pose proof PFS_A as (_ & _ & PFC & _).
  pose proof (c11_selA k fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp b e d1 ra gp t0 t1 t2 a0 a1 a2 a4
                a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc HW) as SEL.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _ & _ & _ & _ & _ & LOW & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN in LOW.
  destruct HC as ((j0 & j16 & j1 & w8 & HF & HW8) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZLA : zlen (b :: e :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
  pose proof (Forall_inv_tail (Forall_inv_tail DRNG)) as DR1.
  assert (CR : 0 <= (if 1 <=? zlen d1 then nth 0 d1 0 else 1) < 256).
  { destruct d1 as [|x d2]; [replace (1 <=? zlen (@nil Z)) with false by reflexivity; lia |]. pose proof (Forall_inv DR1) as XR. cbv beta in XR.
    replace (1 <=? zlen (x :: d2)) with true by (symmetry; apply Z.leb_le; unfold zlen; cbn [length]; lia).
    exact XR. }
  assert (BYS : 0 < zlen d1 -> exists bsh, bytes_at bsegs m (dp + 2) [Z_to_bv 8 (nth 0 d1 0)]
                                          /\ bytes_at bsegs m (shad (dp + 2)) [bsh] /\ sh_ok bsh (dp + 2)).
  { intros Z1. destruct d1 as [|x d2]; [exfalso; unfold zlen in Z1; cbn [length] in Z1; lia |].
    assert (Z2 : 0 < zlen (b :: e :: x :: d2)) by lia.
    destruct (ACC Z2 2 ltac:(lia)) as (bsh & SHB & SHK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: x :: d2)) 2 (Z_to_bv 8 x) DATA eq_refl) as BY.
    change (Z.of_nat 2) with 2 in BY. exists bsh. cbn [nth]. split; [exact BY |]. split; [exact SHB | exact SHK]. }
  destruct (PFC _ CR) as (out & HO & HL).
  change (b :: e :: d1) with ([b; e] ++ d1) in HW.
  assert (ZPR : 0 < zlen ([b; e] ++ d1)) by (unfold zlen; cbn [app length]; lia).
  eapply (c11_walk_callA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] d1 FMT_C_A FMT_C
            [GaInt (if 1 <=? zlen d1 then nth 0 d1 0 else 1)] out t0 t1 t2
            (wz (if 1 <=? zlen d1 then nth 0 d1 0 else 1)) a4 a5 a6 a7 (wz (zlen (b :: e :: d1))) s6v (wz dp) s10v s11v
            t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK ZPR HW FRM ROOM FDO MST HA).
  - eapply evt_cut; [exact SEL |]. intros ms (a2' & ->).
    eapply evt_mono; [exact (c11_w2 lo usp sp1 f dp (Z.of_nat k) e d1 (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a2' a4 a5
                               a6 a7 (wz (zlen (b :: e :: d1))) s6v s10v s11v t3 t4 t5 t6 F fc m HM HF MI ltac:(lia)
                               ltac:(lia) DPOS
                               ltac:(lia) ltac:(lia) ltac:(lia) DR1 BYS) |].
    intros ms <-. exists (wz 2147450880). reflexivity.
  - exact HO.
  - apply vsh_cA.
  - exact HL.
  - exact fmt_c_atA.
  - unfold FMT_D_A, FMT_C_A. lia.
  - unfold FMT_D_A, FMT_C_A, FMT_C, zlen. cbn [length]. lia.
  - intros a3'. cbn [GzPrintf.vargs_ok GzPrintf.varg_ok].
    split; [split; [unfold in_int; lia | rewrite unsigned_lit by lia; reflexivity] | exact I].
  - intros a3'. reflexivity.
Qed.

End Case11S.
