(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessPreP — the prologue's head on gzio_fuzzer's PATCHED ASan harness (GzH/HarnessPro's
    first two calls on the patched harness)

    From LLVMFuzzerTestOneInput's entry: the frame, the fake frame (__asan_stack_malloc_1: HarnessHeadP's
    [hwp_head]), the template copied into it (__asan_memcpy: HarnessTplP's [hwp_tpl]), mkstemp(f + 32) and
    close(fd), as implMA of fuzz_one_p's first two calls; the world after close is [hworldA_cl].  mkstemp and close
    come in by their call_contract_A forms ([mkstemp_stmtA], [close_stmtA]; GzBH/MuslSealB's and musl's close
    stretches give them).  The rest (the mode cell's VLA: the ART stage's alloca contracts; gzopen; the loop; the
    epilogue) is the continuation. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessHeadP HarnessTplP HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition hcellsP_cl (m : mem) (usp sp1 f : Z) (c48 : cell) (rsav : list word) : Prop :=
  (exists ja jb' jc jd jb, rw_cells bsegs m sp1
     [CB 48 ja; c48; CB 8 jb'; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f); C8 (wz 0);
      CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])
  /\ csize c48 = 8%nat
  /\ rw_cells bsegs m (usp + -104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells bsegs m f hw_hd
  /\ rw_cells bsegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells bsegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jw, rw_cells bsegs m (f + 64) [CB 20 jw])
  /\ (exists je, rw_cells bsegs m (f + 128) [CB 4 je])
  /\ (exists ve, rw_cells bsegs m D_defs.ERRNO_A [C4 ve]).

Lemma hwa_stk_eq : forall (m : mem) lo hi hi', stk bsegs m lo hi -> hi = hi' -> stk bsegs m lo hi'.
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
    touch), checked by the interceptors it calls ([Bs]); it becomes "gzio.aef000" (GzH/HarnessPro's [MKSTEMP] on the
    ASan image).  musl's open reads the stack guard; a failed open writes errno ([ERRNO_IV]). *)
Variable mk_stk : Z.
Definition mkstemp_stmtA : Prop :=
  forall (T fT : Z) (kT : nat),
  call_contract_A HW_MKSTEMP mk_stk 0 0 0 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    ((T, T + 12) :: ERRNO_IV) [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ => a0 = wz T /\ client c s sp T 16
       /\ In (fT, kT) (cl_frames c) /\ fT <= T /\ T + 16 <= fT + fs_size kT - 8 /\ T mod 8 = 0
       /\ bytes_at bsegs m T (gz_bytes HW_TPL0)
       /\ (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) /\ exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g])
    (fun _ _ _ _ => [(T, 12)])
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ bytes_at bsegs m' T (gz_bytes (GZIO_NAME ++ [0]))
       /\ exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).

(** close(fd), for what mkstemp returns (GzH/HarnessPro's [CLOSE] on the ASan image); close(-1) writes errno. *)
Definition close_stmtA : Prop :=
  forall (O : list (ptr * Z)) (fd : Z),
  (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract_A HW_CLOSE 32 0 0 0 O (c_close gops fd) ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = gzw fd /\ exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => []) (fun _ _ m' _ => exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).

(** The world after close returns (0x86430): the entry's, the frame since the entry at the driver's client [c], the
    env at [cl_push c (f, 1)] (nothing owned yet), the harness's cells, the input, the runtime with the fake frame
    pushed and one credit spent, the entry's budgets, the input in a client chunk, and the fake frame no client
    memory at the entry. *)
Definition hworldA_cl (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word)
    (sp1 f : Z) (c48 : cell) (s : St) (m : mem) (Σ : rts RT) (Data : Z) (d : list Z) : Prop :=
  envA Σ0 c s0st m00 [] (wz usp) tp lo /\ ART RT Σ0 m00 /\ frame c s0st s m00 m (wz usp) ERRNO_IV
  /\ envA Σ (cl_push c (f, 2%nat)) s m [] (wz sp1) tp lo
  /\ hcellsP_cl m usp sp1 f c48 rsav
  /\ bytes_at bsegs m Data (gz_bytes d) /\ Forall (fun x => 0 <= x < 256) d
  /\ (0 < zlen d -> acc bsegs m Data (zlen d))
  /\ client (cl_push c (f, 2%nat)) s (wz sp1) Data (zlen d) /\ 0 < Data /\ Data + zlen d <= lo /\ zlen d < 2 ^ 26
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 256 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo sp1
  /\ rt_frames RT Σ = (f, 2%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ rt_credit RT Σ0 - rt_credit RT Σ <= HARNESS_FRAME_CR
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen d -> exists p n, In (p, n) (cl_live c) /\ p <= Data /\ Data + zlen d <= p + n)
  /\ (forall x, f <= x < f + 256 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  (* W2: no VLA yet, so the entry's stack shadow and its ceiling, above the entry's sp *)
  /\ rt_vsh RT Σ = rt_vsh RT Σ0 /\ usp <= rt_ceil RT Σ0.

(** The runtime calls of the head (HarnessHeadP / HarnessTplP's hypotheses), and the laws.  The both image's fake
    frame is of class 2. *)
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
Hypothesis AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
Hypothesis ACCT : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m HW_TPL 12.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

(** The head and the template's copy, from the entry to mkstemp's entry (HarnessHeadP's [hwp_head], then
    HarnessTplP's [hwp_tpl]): the fake frame pushed, the env at the pushed client at sp1, the frame since the entry
    at [c], the client's memory at the entry unchanged, and the fake frame no client memory at the entry. *)
Lemma pre_mkA : forall (usp : Z) (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop)
    (Data n : Z),
  envA Σ c s m [] (wz usp) tp lo -> stk bsegs m lo usp -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + FUZZ_STACK_GZ <= usp -> usp + 16 <= USTACK_TOP -> usp mod 16 = 0 ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m ->
  (length (rt_frames RT Σ) + FUZZ_FK_GZ <= FRAMES_MAX)%nat -> FUZZ_CR_GZ <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz Data) (wz n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                                          s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc HW_ENTRY m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m5 : mem) (w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word)
                      (F' : bvmap 5 word),
       ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_MK) (wz sp1) gp tp w0 w1 w2 (wz usp) (wz sp1) (wz (f + 32)) e1 e2 e3 e4 e5
                              e6 e7 (wz f) (wz (f ≫ 3 + 2147450880)) (wz Data) (wz n) (wz f) (wz (f + 32)) (wz (-8))
                              s9 s10 s11 w3 w4 w5 w6 F' fc HW_MKSTEMP m5)) cf
       /\ envA Σ1 (cl_push c (f, 2%nat)) s m5 [] (wz sp1) tp lo /\ frame c s s m m5 (wz usp) []
       /\ rt_frames RT Σ1 = (f, 2%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
       /\ rt_vsh RT Σ1 = rt_vsh RT Σ
       /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
       /\ ART RT Σ1 m5 /\ mem_inv bsegs m5 /\ stk bsegs m5 lo sp1
       /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0
       /\ 0 < f /\ f mod 64 = 0 /\ f + 256 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
       /\ (exists ja jc jd jb, rw_cells bsegs m5 sp1 [CB 64 ja; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd;
                                                    C8 (wz f); C8 (wz 0);
                                                    CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb])
       /\ rw_cells bsegs m5 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
       /\ rw_cells bsegs m5 f hw_hd /\ bytes_at bsegs m5 (f + 32) (gz_bytes HW_TPL0)
       /\ rw_cells bsegs m5 (f ≫ 3 + 2147450880) hw_sh
       /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m5
       /\ (forall x, f <= x < f + 256 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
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
  assert (TPA' : tp = wz 0x604d18) by (rewrite TPA; reflexivity).
  assert (LOB : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP, FUZZ_STACK_GZ in *; lia).
  eapply cps_seq; [eapply hwp_head; eassumption|].
  apply cps_of_each. intros c1 (Σ1 & sp1 & f & m3 & t0' & t1' & t2' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA1
                               & HH).
  destruct HH as (FRS1 & LV1 & SP1 & CRD1 & ART3 & MI3 & WM3 & HSP & S32 & F0 & F64 & FLO & FHI & STK3
                  & (ja & jc & jb & FR3) & SAV3 & HDR3 & SHF3 & AG03 & VSH1).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOS96 : lo + 0x3fe00 <= sp1 - 96) by (unfold FUZZ_STACK_GZ in LOU; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  assert (FLO' : f + 256 <= lo) by lia.
  (* the both image stores the name's address at sp1 + 64 after the copy: that cell apart, in the frame's first
     80 bytes *)
  apply (rw_cells_split_CB bsegs _ _ [] 80 ja
           [C8 (wz SHB); CB 32 jc; C8 (wz f); C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb] [64; 8; 8]%nat)
    in FR3; [| reflexivity].
  cbn [mk_CB_cells app] in FR3.
  assert (H64 : exists j64, rw_cells bsegs m3 (sp1 + 64) [CB 8 j64]).
  { lazymatch type of FR3 with rw_cells _ _ _ (?c1 :: ?c2 :: ?rest) =>
      change (c1 :: c2 :: rest) with ([c1] ++ [c2] ++ rest) in FR3 end.
    apply rw_cells_app in FR3 as (_ & FR3). cbn [cells_size csize Nat.add] in FR3.
    apply rw_cells_app in FR3 as (FR3 & _).
    replace (sp1 + Z.of_nat 64) with (sp1 + 64) in FR3 by lia. eexists. exact FR3. }
  destruct H64 as (j64 & H64).
  eapply cps_seq.
  { eapply cps_conseq; [| intros c0 E; subst c0; exact HA1 | intros c' H; exact H].
    apply (hwp_tpl RT AF MCP AFW ACCT Σ1 PMc usp sp1 lo f gp tp t0' t1' t2' a6' a7' (wz Data) (wz n) s9 s10 s11
             t3' t4' t5' t6' F' fc m3 j64 FDO MST ART3 MI3 STK3); try lia.
    - exact INF.
    - pose proof (af_frames_align RT AF Σ1 m3 f 2 ART3 INF) as (_ & SG). exact SG.
    - exact SHF3.
    - exact H64. }
  apply cps_of_each. intros c2 (m4 & m5 & w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & HA2
                               & AFT & PRE & BY & MU5 & WM5 & MI5 & C64).
  destruct AFT as (ART4 & MI4 & WM4 & STK4).
  (* what the template's copy keeps: client memory at Σ1 outside the template *)
  assert (KP4 : forall a : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) sp1 (bv_unsigned a) ->
                  ~ (f + 32 <= bv_unsigned a < f + 32 + 12) -> m4 a = m3 a) by exact PRE.
  (* the new frame and its shadow were no client memory at the entry *)
  assert (NF : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 96) x ->
                 ~ (f <= x < f + 256) /\ ~ (f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 f 2 (sp1 - 96) x ART3 FRS1 LV1 SP1 ltac:(lia) Hx) as [N1 N2].
    change (fs_size 2) with 256 in N1, N2.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    rewrite (shad_add f 256) in N2 by (Z.div_mod_to_equations; lia). unfold shad, SHB in N2. rewrite E3.
    change (256 / 8) with 32 in N2. split; [exact N1 | exact N2]. }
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
  assert (FR4 : ltac:(lazymatch type of FR3 with rw_cells _ _ _ ?L => exact (rw_cells bsegs m4 sp1 L) end)).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ FR3). intros a Ha. apply KP4.
    - left. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, !Nat2Z.inj_add, Z2Nat.id in Ha by lia.
      unfold USTACK_TOP in *. lia.
    - intros Ht. lia. }
  assert (SAV4 : rw_cells bsegs m4 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ SAV3). intros a Ha. apply KP4.
    - left. unfold hw_saved in Ha. cbn [cells_size csize Nat.add] in Ha. unfold USTACK_TOP in *. lia.
    - intros Ht. lia. }
  assert (HDR4 : rw_cells bsegs m4 f hw_hd).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ HDR3). intros a Ha. unfold hw_hd in Ha. cbn [cells_size csize Nat.add] in Ha.
    apply KP4; [| intros Ht; lia]. right; right; right; left. exists f, 2%nat. split; [exact INF|].
    change (fs_size 2) with 256. lia. }
  assert (SHF4 : rw_cells bsegs m4 (f ≫ 3 + 2147450880) hw_sh).
  { assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    apply (rw_cells_agree_nw bsegs m3 m4 _ _ SHF3). intros a Ha. unfold hw_sh in Ha. cbn [cells_size csize Nat.add] in Ha.
    apply KP4.
    - right; right; right; right. exists f, 2%nat. split; [exact INF|].
      change (fs_size 2) with 256. rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). unfold shad, SHB.
      rewrite E3 in Ha. change (256 / 8) with 32. lia.
    - intros Ht. rewrite E3 in Ha. destruct FHI as [FH | FH]; Z.div_mod_to_equations; lia. }
  assert (STK4u : stk bsegs m4 lo usp).
  { assert (K1 : stk bsegs m4 sp1 (usp + -104)).
    { pose proof (stk_of_rw_cells bsegs m4 _ _ FR4) as K. eapply hwa_stk_eq; [exact K|].
      cbn [cells_size csize]. rewrite Nat.add_0_r, !Nat2Z.inj_add, Z2Nat.id by lia. lia. }
    assert (K2 : stk bsegs m4 (usp + -104) usp).
    { pose proof (stk_of_rw_cells bsegs m4 _ _ SAV4) as K. eapply hwa_stk_eq; [exact K|].
      unfold hw_saved. cbn [cells_size csize Nat.add]. lia. }
    apply (stk_merge bsegs m4 _ sp1 _ STK4); [| lia].
    exact (stk_merge bsegs m4 _ (usp + -104) _ K1 K2 ltac:(lia)). }
  (* THE BOTH IMAGE: the store of the name's address at sp1 + 64 (m4 -> m5, [hwp_tplret] inside [hwp_tpl]).  What
     held at m4 holds at m5: the store is in the harness's own frame, on the stack. *)
  assert (ACL : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> usp <= x \/ x < lo).
  { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x ART0 LOW (fun e H => H) (fun e H => H) Hx). }
  assert (AG05 : agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m5).
  { eapply agree_trans; [exact AG04|]. apply (agree_of_munch _ _ _ _ MU5). intros x Hx. cbn [outside].
    split; [| exact I]. destruct (ACL x Hx); lia. }
  assert (ART5 : ART RT Σ1 m5).
  { apply (ART_of_munch RT AF Σ1 m4 m5 _ lo ART4 ltac:(rewrite SP1; exact LOW) MU5 WM5).
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia| apply wclient_nil]. }
  assert (STK5 : stk bsegs m5 lo sp1) by exact (stk_wmono' m4 m5 lo sp1 STK4 WM5).
  assert (STK5u : stk bsegs m5 lo usp) by exact (stk_wmono' m4 m5 lo usp STK4u WM5).
  assert (SAV5 : rw_cells bsegs m5 (usp + -104) (hw_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. unfold hw_saved.
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (HDR5 : rw_cells bsegs m5 f hw_hd).
  { eapply (rw_cells_transport bsegs _ m4 m5); [exact HDR4| exact MU5| exact WM5|]. unfold hw_hd.
    cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (SHF5 : rw_cells bsegs m5 (f ≫ 3 + 2147450880) hw_sh).
  { assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    eapply (rw_cells_transport bsegs _ m4 m5); [exact SHF4| exact MU5| exact WM5|]. unfold hw_sh.
    cbn [cells_size csize Nat.add disjoint_from]. rewrite E3. unfold USTACK_TOP in *. Z.div_mod_to_equations. lia. }
  assert (BY5 : bytes_at bsegs m5 (f + 32) (gz_bytes HW_TPL0)).
  { apply (bytes_at_transport bsegs [(sp1 + 64, sp1 + 72)] m4 m5 _ _ BY MU5).
    change (Z.of_nat (length (gz_bytes HW_TPL0))) with 12. cbn [disjoint_from]. lia. }
  (* the frame at m5: its first 64 bytes, the cell written, the rest *)
  assert (FR5 : exists ja' jc' jd', rw_cells bsegs m5 sp1
                  [CB 64 ja'; C8 (wz (f + 32)); CB 8 jc'; C8 (wz SHB); CB 32 jd'; C8 (wz f); C8 (wz 0);
                   CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
  { lazymatch type of FR4 with rw_cells _ _ _ (?c1 :: ?c2 :: ?rest) =>
      change (c1 :: c2 :: rest) with ([c1] ++ [c2] ++ rest) in FR4 end.
    apply rw_cells_app in FR4 as (P1 & P23). cbn [cells_size csize Nat.add] in P23.
    apply rw_cells_app in P23 as (_ & P3). cbn [cells_size csize Nat.add] in P3.
    replace (sp1 + Z.of_nat 64 + Z.of_nat 8) with (sp1 + 72) in P3 by lia.
    pose proof (rw_cells_transport bsegs [(sp1 + 64, sp1 + 72)] m4 m5 _ _ P1 MU5 WM5) as P1'.
    cbn [cells_size csize Nat.add disjoint_from] in P1'. specialize (P1' ltac:(lia)).
    pose proof (rw_cells_transport bsegs [(sp1 + 64, sp1 + 72)] m4 m5 _ _ P3 MU5 WM5) as P3'.
    cbn [disjoint_from] in P3'. specialize (P3' ltac:(split; [right; lia| exact I])).
    lazymatch type of P1' with rw_cells _ _ _ [CB 64 ?a1] =>
    lazymatch type of P3' with rw_cells _ _ _ (CB 8 ?a3 :: ?tl) =>
      exists a1, a3, jc;
      apply (proj2 (rw_cells_app m5 sp1 [CB 64 a1] (C8 (wz (f + 32)) :: CB 8 a3 :: tl)));
      split; [exact P1'|];
      cbn [cells_size csize Nat.add];
      apply (proj2 (rw_cells_app m5 (sp1 + Z.of_nat 64) [C8 (wz (f + 32))] (CB 8 a3 :: tl)));
      split; [replace (sp1 + Z.of_nat 64) with (sp1 + 64) by lia; exact C64|];
      cbn [cells_size csize Nat.add];
      replace (sp1 + Z.of_nat 64 + Z.of_nat 8) with (sp1 + 72) by lia; exact P3'
    end end. }
  destruct FR5 as (ja' & jc' & jd' & FR5).
  (* the env and the frame at the entry's sp, across the head, the copy and the store (law_A_keep at the entry
     state) *)
  assert (ENVk : env c s m5 [] (wz usp) tp lo /\ frame c s s m m5 (wz usp) []).
  { apply (HlawA Σ Σ c s m [] (wz usp) tp lo s m m5 [] (wz usp) ENV ART0 ltac:(lia) ENV ART0); [| | exact MI5 |].
    - intros a Ha _ _. exact (AG05 a ltac:(rewrite EUU in Ha; exact Ha)).
    - exact (wmono_trans bsegs m m4 m5 (wmono_trans bsegs m m3 m4 WM3 WM4) WM5).
    - rewrite EUU. exact STK5u. }
  destruct ENVk as (E4 & FR04).
  (* down to sp1, then the pushed client *)
  pose proof (L_push c s m5 m5 [] (wz usp) (wz sp1) tp lo E4) as E4s.
  assert (EUS : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  rewrite EUS, EUU in E4s.
  specialize (E4s ltac:(lia) (munch_refl _ m5) (wmono_refl bsegs m5) MI5).
  assert (E4p : env (cl_push c (f, 2%nat)) s m5 [] (wz sp1) tp lo).
  { apply (P_envin c (f, 2%nat) s m5 [] (wz sp1) tp lo E4s); [cbn [fst snd]; change (fs_size 2) with 256; lia| |].
    - constructor.
    - exact (proj2 (af_frames_align RT AF Σ1 m3 f 2 ART3 INF)). }
  apply cps_conseq with (P := eq c2) (Q := eq c2); [apply cps_refl | intros c0 E; exact E |].
  intros c' <-.
  exists Σ1, sp1, f, m5, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F2.
  split; [exact HA2|].
  split.
  { split; [exact E4p|]. split; [exact TPA|]. split; [constructor|].
    split; [rewrite P_live, LV1; exact CLL|].
    split; [rewrite P_frames, FRS1; apply incl_cons; [left; reflexivity | apply incl_tl; exact CLF]|].
    rewrite P_live, LV1. exact LEN0. }
  split; [exact FR04|]. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VSH1|].
  split; [exact CRD1|].
  split; [exact ART5|]. split; [exact MI5|]. split; [exact STK5|]. split; [exact HSP|]. split; [exact S32|].
  split; [exact F0|]. split; [exact F64|]. split; [exact FLO|]. split; [exact FHI|].
  split; [exists ja', jc', jd', jb; exact FR5|]. split; [exact SAV5|]. split; [exact HDR5|]. split; [exact BY5|].
  split; [exact SHF5|]. split; [exact AG05|].
  intros x Hx Hc. destruct (NF x Hc) as [N1 N2]. destruct Hx as [Hx | Hx]; [exact (N1 Hx) | exact (N2 Hx)].
Qed.

(** The calls, mkstemp and close, and the laws their posts need. *)
Hypothesis MKSTEMP : mkstemp_stmtA.
Hypothesis CLOSE : close_stmtA.
Hypothesis MKSTK : 0 <= mk_stk <= 0x3f0dc.
Hypothesis LFD : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CLSP : law_client_sp client.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.

(** The prologue's head as implMA: fuzz_one_p's mkstemp, then (harness patch 05) on a created file its close and the
    rest [K] from close's return, at [hworldA_cl]; on a refused mkstemp [KF] from the early return's entry into the
    epilogue's tail (HW_EPI_T, 0x872a8), at the world after mkstemp in the same shape. *)

End PreA.
