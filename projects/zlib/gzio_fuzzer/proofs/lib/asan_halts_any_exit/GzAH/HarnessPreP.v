(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessPreP — the prologue's head on gzio_fuzzer's PATCHED ASan harness (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro's
    first two calls on the patched harness)

    From LLVMFuzzerTestOneInput's entry: the frame, the fake frame (__asan_stack_malloc_1: HarnessHeadP's
    [hwp_head]), the template copied into it (__asan_memcpy: HarnessTplP's [hwp_tpl]), mkstemp(f + 32) and
    close(fd), as implMA of fuzz_one_p's first two calls; the world after close is [hworldA_cl].  mkstemp and close
    come in by their call_contract_A forms ([mkstemp_stmtA], [close_stmtA]; GzAH/MuslSealA's and musl's close
    stretches give them).  The rest (the mode cell's VLA: the ART stage's alloca contracts; gzopen; the loop; the
    epilogue) is the continuation. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessHeadP HarnessTplP HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The harness's memory after close: the frame from [sp1] (its slot at sp1 + 120 holding [f], the one at sp1 + 128
    cleared), the saved registers, the fake frame's descriptor, the sealed name at f + 32 and the fake frame's shadow. *)
Definition hcellsP_cl (m : mem) (usp sp1 f : Z) (rsav : list word) : Prop :=
  (exists ja jb, rw_cells asegs m sp1 [CB 120 ja; C8 (wz f); C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])
  /\ rw_cells asegs m (usp + -104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells asegs m f hw_hd
  /\ rw_cells asegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells asegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists je, rw_cells asegs m (f + 64) [CB 4 je])
  /\ (exists ve, rw_cells asegs m D_defs.ERRNO_A [C4 ve]).

Lemma hwa_stk_eq : forall (m : mem) lo hi hi', stk asegs m lo hi -> hi = hi' -> stk asegs m lo hi'.
Proof. intros m lo hi hi' H E. subst hi'. exact H. Qed.

Section PreA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.

Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation call_contract_A := (call_contract_A addr env frame cl_live cl_frames RT nstep).

(** The sealed mkstemp, as the harness calls it: the template "gzio.XXXXXX" at [T], 8-aligned in one of the
    caller's fake frames [(fT, kT)] with the word after it (which the strlen and strrchr interceptors' word reads
    touch), checked by the interceptors it calls ([Bs]); it becomes "gzio.000000" ([MKSTEMP] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro.v on the
    ASan image).  musl's open reads the stack guard; a failed open writes errno ([ERRNO_IV]). *)
Variable mk_stk : Z.
Definition mkstemp_stmtA : Prop :=
  forall (T fT : Z) (kT : nat),
  call_contract_A HW_MKSTEMP mk_stk 0 0 0 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    ((T, T + 12) :: ERRNO_IV) [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ => a0 = wz T /\ client c s sp T 16
       /\ In (fT, kT) (cl_frames c) /\ fT <= T /\ T + 16 <= fT + fs_size kT - 8 /\ T mod 8 = 0
       /\ bytes_at asegs m T (gz_bytes HW_TPL0)
       /\ (exists v, rw_cells asegs m D_defs.ERRNO_A [C4 v]) /\ exists g, ro_cells asegs m D_iface.SSP_GUARD [C8 g])
    (fun _ _ _ _ => [(T, 12)])
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ bytes_at asegs m' T (gz_bytes (GZIO_NAME ++ [0]))
       /\ exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]).

(** close(fd), for what mkstemp returns ([CLOSE] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro.v on the ASan image); close(-1) writes errno. *)
Definition close_stmtA : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract_A HW_CLOSE 32 0 0 0 O (c_close gops fd) ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = gzw fd /\ exists v, rw_cells asegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => []) (fun _ _ m' _ => exists v, rw_cells asegs m' D_defs.ERRNO_A [C4 v]).

(** The world after close returns (0x86430): the entry's, the frame since the entry at the driver's client [c], the
    env at [cl_push c (f, 1)] (nothing owned yet), the harness's cells, the input, the runtime with the fake frame
    pushed and one credit spent, the entry's budgets, the input in a client chunk, and the fake frame no client
    memory at the entry. *)
Definition hworldA_cl (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word)
    (sp1 f : Z) (s : St) (m : mem) (Σ : rts RT) (Data : Z) (d : list Z) : Prop :=
  envA Σ0 c s0st m00 [] (wz usp) tp lo /\ ART RT Σ0 m00 /\ frame c s0st s m00 m (wz usp) ERRNO_IV
  /\ envA Σ (cl_push c (f, 1%nat)) s m [] (wz sp1) tp lo
  /\ hcellsP_cl m usp sp1 f rsav
  /\ bytes_at asegs m Data (gz_bytes d) /\ Forall (fun x => 0 <= x < 256) d
  /\ (0 < zlen d -> acc asegs m Data (zlen d))
  /\ client (cl_push c (f, 1%nat)) s (wz sp1) Data (zlen d) /\ 0 < Data /\ Data + zlen d <= lo /\ zlen d < 2 ^ 26
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 128 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo sp1
  /\ rt_frames RT Σ = (f, 1%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ rt_credit RT Σ0 - rt_credit RT Σ <= HARNESS_FRAME_CR
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen d -> exists p n, In (p, n) (cl_live c) /\ p <= Data /\ Data + zlen d <= p + n)
  /\ (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  (* W2: no VLA yet, so the entry's stack shadow and its ceiling, above the entry's sp *)
  /\ rt_vsh RT Σ = rt_vsh RT Σ0 /\ usp <= rt_ceil RT Σ0.

(** The runtime calls of the head (HarnessHeadP / HarnessTplP's hypotheses), and the laws. *)
Hypothesis SM1 : stack_malloc_contract RT 1.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
Hypothesis AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).
Hypothesis ACCT : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc asegs m HW_TPL 12.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

(** The head and the template's copy, from the entry to mkstemp's entry (HarnessHeadP's [hwp_head], then
    HarnessTplP's [hwp_tpl]): the fake frame pushed, the env at the pushed client at sp1, the frame since the entry
    at [c], the client's memory at the entry unchanged, and the fake frame no client memory at the entry. *)
Lemma pre_mkA : forall (usp : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop)
    (Data n : Z),
  envA Σ c s m [] (wz usp) tp lo -> stk asegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + FUZZ_STACK_GZ <= usp -> usp + 16 <= USTACK_TOP -> usp mod 16 = 0 ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m ->
  (length (rt_frames RT Σ) + FUZZ_FK_GZ <= FRAMES_MAX)%nat -> FUZZ_CR_GZ <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz Data) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                          s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc HW_ENTRY m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m4 : mem) (w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word)
                      (F' : bvmap 5 word),
       ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_MK) (wz sp1) gp tp w0 w1 w2 (wz usp) (wz sp1) (wz (f + 32)) e1 e2 e3 e4 e5
                              e6 e7 (wz f) (wz (f ≫ 3 + 2147450880)) (wz n) (wz (-8)) s6 (wz f) (wz Data) (wz (f + 32)) s10
                              (wz 2147450880) w3 w4 w5 w6 F' fc HW_MKSTEMP m4)) cf
       /\ envA Σ1 (cl_push c (f, 1%nat)) s m4 [] (wz sp1) tp lo /\ frame c s s m m4 (wz usp) []
       /\ rt_frames RT Σ1 = (f, 1%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
       /\ rt_vsh RT Σ1 = rt_vsh RT Σ
       /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
       /\ ART RT Σ1 m4 /\ mem_inv asegs m4 /\ stk asegs m4 lo sp1
       /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0
       /\ 0 < f /\ f mod 64 = 0 /\ f + 128 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
       /\ (exists ja jb, rw_cells asegs m4 sp1 [CB 120 ja; C8 (wz f); C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])
       /\ rw_cells asegs m4 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
       /\ rw_cells asegs m4 f hw_hd /\ bytes_at asegs m4 (f + 32) (gz_bytes HW_TPL0)
       /\ rw_cells asegs m4 (f ≫ 3 + 2147450880) hw_sh
       /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m4
       /\ (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
             ~ aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 96) x)).
Proof.
  intros until n. intros ENV STK0 LOW LOU UTOP U16 FDO MST ART0 BFK BCR.
  pose proof ENV as (E0 & TPA & _ & CLL & CLF & LEN0).
  pose proof Hlaws as (L_mi & _ & _ & _ & _ & L_push & _ & _ & _ & L_trans & _ & _ & _).
  pose proof Hpush as (P_live & P_frames & P_envin & _ & _ & _ & _ & _).
  pose proof (L_mi _ _ _ _ _ _ _ E0) as MI0.
  pose proof (af_sp0_win RT AF Σ m ART0) as SPW.
  pose proof (af_sp0_range RT AF Σ m ART0) as SPR.
  assert (E34 : FUZZ_CR_GZ = 17179869184) by reflexivity.
  assert (LOU' : lo + 272 + RT_STACK <= usp) by (unfold FUZZ_STACK_GZ, RT_STACK in *; lia).
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by (unfold FUZZ_FK_GZ in BFK; lia).
  assert (CR1 : 1 <= rt_credit RT Σ) by lia.
  assert (TPA' : tp = wz 0x602418) by (rewrite TPA; reflexivity).
  assert (LOB : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP, FUZZ_STACK_GZ in *; lia).
  eapply cps_seq; [eapply hwp_head; eassumption|].
  apply cps_of_each. intros c1 (Σ1 & sp1 & f & m3 & t0' & t1' & t2' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA1
                               & HH).
  destruct HH as (FRS1 & LV1 & SP1 & CRD1 & ART3 & MI3 & WM3 & HSP & S32 & F0 & F64 & FLO & FHI & STK3 & (ja & jb & FR3)
                  & SAV3 & HDR3 & SHF3 & AG03 & VSH1).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOS96 : lo + 0x3fe00 <= sp1 - 96) by (unfold FUZZ_STACK_GZ in LOU; lia).
  assert (INF : In (f, 1%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  assert (FLO' : f + 128 <= lo) by lia.
  eapply cps_seq.
  { eapply cps_conseq; [| intros c0 E; subst c0; exact HA1 | intros c' H; exact H].
    apply (hwp_tpl RT AF MCP AFW ACCT Σ1 PMc usp sp1 lo f gp tp t0' t1' t2' a5' a6' a7' (wz Data) (wz n) (wz (-8)) s6 s10
             t3' t4' t5' t6' F' fc m3 FDO MST ART3 MI3 STK3); try lia.
    - exact INF.
    - pose proof (af_frames_align RT AF Σ1 m3 f 1 ART3 INF) as (_ & SG). exact SG.
    - exact SHF3. }
  apply cps_of_each. intros c2 (m4 & w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & HA2 & AFT
                               & PRE & BY).
  destruct AFT as (ART4 & MI4 & WM4 & STK4).
  (* what the template's copy keeps: client memory at Σ1 outside the template *)
  assert (KP4 : forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp1 (bv_unsigned a) ->
                  ~ (f + 32 <= bv_unsigned a < f + 32 + 12) -> m4 a = m3 a) by exact PRE.
  (* the new frame and its shadow were no client memory at the entry *)
  assert (NF : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 96) x ->
                 ~ (f <= x < f + 128) /\ ~ (f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 f 1 (sp1 - 96) x ART3 FRS1 LV1 SP1 ltac:(lia) Hx) as [N1 N2].
    change (fs_size 1) with 128 in N1, N2.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    rewrite (shad_add f 128) in N2 by (Z.div_mod_to_equations; lia). unfold shad, SHB in N2. rewrite E3.
    change (128 / 8) with 16 in N2. split; [exact N1 | exact N2]. }
  (* the client's memory at the entry, at usp: unchanged by the head (agree_on) and by the copy (KP4) *)
  assert (AG04 : agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m4).
  { intros a Ha. rewrite <- (AG03 a Ha). apply KP4.
    - apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Ha | intros e He; rewrite LV1; exact He
      | intros e He; rewrite FRS1; right; exact He | lia].
    - intros Ht. assert (Ha' : aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 96) (bv_unsigned a))
        by (apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Ha | intros e He; exact He
            | intros e He; exact He | lia]).
      destruct (NF _ Ha') as [N1 _]. lia. }
  (* the stack from lo to usp at m4: the free stack, the frame, the junk, the saved registers *)
  assert (FR4 : rw_cells asegs m4 sp1 [CB 120 ja; C8 (wz f); C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ FR3). intros a Ha. apply KP4.
    - left. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, !Nat2Z.inj_add, Z2Nat.id in Ha by lia.
      unfold USTACK_TOP in *. lia.
    - intros Ht. lia. }
  assert (SAV4 : rw_cells asegs m4 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ SAV3). intros a Ha. apply KP4.
    - left. unfold hw_saved in Ha. cbn [cells_size csize Nat.add] in Ha. unfold USTACK_TOP in *. lia.
    - intros Ht. lia. }
  assert (HDR4 : rw_cells asegs m4 f hw_hd).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ HDR3). intros a Ha. unfold hw_hd in Ha. cbn [cells_size csize Nat.add] in Ha.
    apply KP4; [| intros Ht; lia]. right; right; right; left. exists f, 1%nat. split; [exact INF|].
    change (fs_size 1) with 128. lia. }
  assert (SHF4 : rw_cells asegs m4 (f ≫ 3 + 2147450880) hw_sh).
  { assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    apply (rw_cells_agree_nw asegs m3 m4 _ _ SHF3). intros a Ha. unfold hw_sh in Ha. cbn [cells_size csize Nat.add] in Ha.
    apply KP4.
    - right; right; right; right. exists f, 1%nat. split; [exact INF|].
      change (fs_size 1) with 128. rewrite (shad_add f 128) by (Z.div_mod_to_equations; lia). unfold shad, SHB.
      rewrite E3 in Ha. change (128 / 8) with 16. lia.
    - intros Ht. rewrite E3 in Ha. destruct FHI as [FH | FH]; Z.div_mod_to_equations; lia. }
  assert (STK4u : stk asegs m4 lo usp).
  { assert (K1 : stk asegs m4 sp1 (usp + -104)).
    { pose proof (stk_of_rw_cells asegs m4 _ _ FR4) as K. eapply hwa_stk_eq; [exact K|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, !Nat2Z.inj_add, Z2Nat.id by lia. lia. }
    assert (K2 : stk asegs m4 (usp + -104) usp).
    { pose proof (stk_of_rw_cells asegs m4 _ _ SAV4) as K. eapply hwa_stk_eq; [exact K|].
      unfold hw_saved. cbn [cells_size csize Nat.add]. lia. }
    apply (stk_merge asegs m4 _ sp1 _ STK4); [| lia].
    exact (stk_merge asegs m4 _ (usp + -104) _ K1 K2 ltac:(lia)). }
  (* the env and the frame at the entry's sp, across the head and the copy (law_A_keep at the entry state) *)
  assert (ENVk : env c s m4 [] (wz usp) tp lo /\ frame c s s m m4 (wz usp) []).
  { apply (HlawA Σ Σ c s m [] (wz usp) tp lo s m m4 [] (wz usp) ENV ART0 ltac:(lia) ENV ART0); [| | exact MI4 |].
    - intros a Ha _ _. exact (AG04 a ltac:(rewrite EUU in Ha; exact Ha)).
    - exact (wmono_trans asegs m m3 m4 WM3 WM4).
    - rewrite EUU. exact STK4u. }
  destruct ENVk as (E4 & FR04).
  (* down to sp1, then the pushed client *)
  pose proof (L_push c s m4 m4 [] (wz usp) (wz sp1) tp lo E4) as E4s.
  assert (EUS : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  rewrite EUS, EUU in E4s.
  specialize (E4s ltac:(lia) (munch_refl _ m4) (wmono_refl asegs m4) MI4).
  assert (E4p : env (cl_push c (f, 1%nat)) s m4 [] (wz sp1) tp lo).
  { apply (P_envin c (f, 1%nat) s m4 [] (wz sp1) tp lo E4s); [cbn [fst snd]; change (fs_size 1) with 128; lia| |].
    - constructor.
    - exact (proj2 (af_frames_align RT AF Σ1 m3 f 1 ART3 INF)). }
  apply cps_conseq with (P := eq c2) (Q := eq c2); [apply cps_refl | intros c0 E; exact E |].
  intros c' <-.
  exists Σ1, sp1, f, m4, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F2.
  split; [exact HA2|].
  split.
  { split; [exact E4p|]. split; [exact TPA|]. split; [constructor|].
    split; [rewrite P_live, LV1; exact CLL|].
    split; [rewrite P_frames, FRS1; apply incl_cons; [left; reflexivity | apply incl_tl; exact CLF]|].
    rewrite P_live, LV1. exact LEN0. }
  split; [exact FR04|]. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VSH1|].
  split; [exact CRD1|].
  split; [exact ART4|]. split; [exact MI4|]. split; [exact STK4|]. split; [exact HSP|]. split; [exact S32|].
  split; [exact F0|]. split; [exact F64|]. split; [exact FLO|]. split; [exact FHI|].
  split; [exists ja, jb; exact FR4|]. split; [exact SAV4|]. split; [exact HDR4|]. split; [exact BY|].
  split; [exact SHF4|]. split; [exact AG04|].
  intros x Hx Hc. destruct (NF x Hc) as [N1 N2]. destruct Hx as [Hx | Hx]; [exact (N1 Hx) | exact (N2 Hx)].
Qed.

(** The calls, mkstemp and close, and the laws their posts need. *)
Hypothesis MKSTEMP : mkstemp_stmtA.
Hypothesis CLOSE : close_stmtA.
Hypothesis MKSTK : 0 <= mk_stk <= 0x3f0d4.
Hypothesis LFD : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CLSP : law_client_sp client.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.

(** The prologue's head as implMA: fuzz_one_p's mkstemp, then (harness patch 05) on a created file its close and the
    rest [K] from close's return, at [hworldA_cl]; on a refused mkstemp [KF] from the early return's entry into the
    epilogue's tail (HW_EPI_T, 0x872d0), at the world after mkstemp in the same shape. *)

End PreA.
