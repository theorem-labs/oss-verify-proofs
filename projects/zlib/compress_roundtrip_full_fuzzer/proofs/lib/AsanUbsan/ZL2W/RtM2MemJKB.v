(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2MemJKB — the in-memory stream at JM on the both image (RtImageB), BUDGET-INDEXED (      ,           ;
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
                s2 /                   s4).  NEW.  [m2_memJKB] proves       's RtM3DefsJKB [m2_mem_stmtJKB].
    Made by a three-way merge (git merge-file         , g-residue's              on the conflict hunks, then a hand
    pass), as         made RtM2WholeJKB: ours = the F4 A K form RtM2MemJK          (                 , F4 U6 over KFIX;
              s4: the B K forms come from the F4 A texts), base = RtM2MemA          (g-residue's              over it
    regenerates the first JK edition), theirs =       's RtM2MemB         ; ours and base first take MemB's A -> B
    names (                  , then                                         's shared-kit names).  So the A K form's glue (the ghost invariant [envGk k rrm] beside env: mespJ / mretJ /
    mretJ0 / mwriteJ; each callee call through GzCallJB / GzCallJ3B on RtM2MemDefsJKB's K specs; the two releases in
    the exit's evt stretch through RtM2FsEJKB; F4 U6's telescoped deflate-step floor, a data bound with no fuel in it)
    sits on MemB's walk (the frame below the save area at SP0 - 256, the spill slots at S1 + 24, the B loop registers,
    UB_rt_entry_mem's W9l .. W14r).
    B differences in the K glue: the K modules are the B twins (GzCallJB, GzCallJ3B, RtEnvLawsJB / J2B, RtShomeB,
    RtM2MemDefsJKB, RtM2FsEJKB,        's RtM2FsFFB, RtHarnCfB, W5B's RT_iface, W5E's ImplJA); run_end's ASan row is
    [lmb_ret_re;        ], and its caller frame is the save area's frame record (RtHarnCfB.sv_saves_cells).
    v6 (         ,         G10,           ): RtM2MemB v6's port carried hunk by hunk (                 ), the rest by
    hand: the 1568-byte frame (196 shadow bytes, plan at FR + 1072, d[] at FR + 1120), the v6 registers, slot 48's word
    [w] in mtop / mcells / mhm, W9l's two-part write (mwriteJ on the run, the new mwrite_topJ on slot 48), the releases'
    returns lmb_ret_rf / lmb_ret_ff. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2KitB3 AsanUbsan.ZL2W.UB_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_entry_plan AsanUbsan.ZL2W.UB_rt_entry_plan Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM3DefsPB
  AsanUbsan.ZL2W.RtM3DefsB AsanUbsan.ZL2W.RtM2PcbB AsanUbsan.ZL2W.RtM2WKitB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain Core.ZL2W.U_cells_conv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtEnvLawsJB AsanUbsan.ZL2W.RtM2MemDefsJKB AsanUbsan.ZL2W.RtM2FsEJKB AsanUbsan.ZL2W.RtM3DefsJKB.
(* F4 U6: deflate_step's result-dependent call contract *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJ3B.
(* section 0's image-level helpers (top level in RtM2MemB) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2MemB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvLawsJ2B
  AsanUbsan.ZL2W.RtShomeB.
(* KFIX: the slot-only LA6 and the harness's caller-frame facts *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtM2FsFFB
  AsanUbsan.ZL2W.RtHarnCfB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section MemJK.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
(** r12: the slot's runtime cells and the slot held (RtM2FsA); LF8 / LF9 carry and place them *)
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
(* KFIX (                 (a)): LA6 at the fake slot only *)
Hypothesis LSOWN : RtM2FsFFB.law_sha_own_ff env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LFF : law_ff_frame frame ffr.
Hypothesis RCX : rcore_xportA z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
(** J: the budget-indexed link family, its K companions, JM_evt's instance facts, the floor's monotonicity *)
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis JLAWS : forall k R, RtEnvLawsJ2B.env_lawsJ2 RT addr env client ffr (glk k R).
(** r3 (g-residue,          ): the release relation is not trivial (at AX: RtEnvAXLawsJK2.ffrelAX_nonvac) *)
Hypothesis LFREL : forall s : St, exists m, ~ ffrel s m.
Hypothesis ARTM_ms : forall Σ, mat_stable (RT_iface.ARTM RT Σ).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis glk_mono : forall k k' R Σ c s m O sp tp lo, k' <= k -> glk k R Σ c s m O sp tp lo -> glk k' R Σ c s m O sp tp lo.
(** J: the callee costs and needs (RtM2MemDefsJKB r1 / RtM2FsEJK's Variables, the instance's), run_init's checked range,
    the stream's bound and the room *)
Variable cost_rta_run_init_spec : (list (ptr * Z)) -> rt_plan -> Z -> Z -> Z.
Variable need_rta_run_init_spec : (list (ptr * Z)) -> rt_plan -> Z -> Z -> Z.
Variable need_rta_deflate_step_spec : (list (ptr * Z)) -> rt_plan -> nat -> (mrun z) -> Z -> Z -> Z -> Z -> (list Z) -> (list Z) -> Z -> Z -> Z.
Variable cost_rta_stream_done_spec : (list (ptr * Z)) -> (mrun z) -> Z -> Z -> Z -> Z.
Variable cost_rta_run_end_spec : (list (ptr * Z)) -> (mrun z) -> Z -> Z -> bool -> Z.
Variable cost_rta_fsfree_spec : Cl -> (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_shclr_spec : (list (ptr * Z)) -> Z -> Z.
Variable chkm : Cl -> St -> mem -> word -> Z -> Z -> Prop.
Variable mscost : rt_plan -> nat -> list Z -> Z.
Variable hneed : Z.
(** F4 U6: deflate_step's potential, its rate per piece byte, its constant per step, its need reserve (RtM2MemDefsJKB
    F4 r1's), and the potential's bound *)
Variable rpot : mrun z -> Z.
Variable rpb rps nmd rpmax : Z.
Hypothesis HRPB : 0 <= rpb.
Hypothesis HRPS : 0 <= rps.
Hypothesis HNMD : 0 <= nmd.
Hypothesis HRPOT : forall r, 0 <= rpot r <= rpmax.
Hypothesis HRPM : 0 <= rpmax.
(** the stream's credit: per-site budgets, nonnegative; the deflate steps' telescoped floor (F4 U6: a data bound,
    with no fuel: at most one fed step per data byte, and the closing step) *)
Hypothesis MSITE : forall (pl : rt_plan) (fuel : nat) (data : list Z),
  exists wI wSD wE wRel : Z,
    0 <= wI /\ 0 <= wSD /\ 0 <= wE /\ 0 <= wRel
    /\ wI + (rpmax + (rpb + rps) * rlen data + rps + nmd) + wSD + wE + wRel <= mscost pl fuel data
    /\ (forall R PL, cost_rta_run_init_spec [] pl R PL <= wI)
    /\ (forall r R PL total, cost_rta_stream_done_spec [] r R PL total <= wSD)
    /\ (forall r R PL fin, cost_rta_run_end_spec [] r R PL fin <= wE)
    /\ (forall c0 FF, cost_rta_fsfree_spec c0 [] FF <= wRel)
    /\ (forall A, cost_rta_shclr_spec [] A <= wRel).
(** the stream's room: run_init's need, and a run's owned blocks plus deflate_step's need *)
Hypothesis MNEED : forall (pl : rt_plan) (fuel : nat),
  (forall R PL, need_rta_run_init_spec [] pl R PL <= hneed)
  /\ (forall fuel' r R PL PE Q exp p fl room, (fuel' <= fuel)%nat ->
        Z.of_nat (length (rown r)) + need_rta_deflate_step_spec [] pl fuel' r R PL PE Q exp p fl room <= hneed).
(** run_init's checked range from the arm: a stack range below the top margin, or a range in the held slot *)
Hypothesis CHKM_R : forall c s m (sp : word) A n FRx, 0 <= n <= 2 ^ 40 ->
  ((bv_unsigned sp <= A /\ A + n + 16 <= UTOP)
   \/ (ffr c s FRx /\ ffheld c s m FRx /\ FRx <= A /\ A + n <= FRx + rta_ff_size - 8)) ->
  chkm c s m sp A n.

Local Notation JMs := (JM step nexit silent MR RT).
Local Notation envGk k R := (GzCallJB.envGJ RT (glk k R)).

Lemma envGk_monoL : forall k k' R Σg c s m O sp tp lo, k' <= k -> envGk k R Σg c s m O sp tp lo -> envGk k' R Σg c s m O sp tp lo.
Proof. intros k k' R Σg c s m O sp tp lo H (Σ & G & Q). exists Σ. split; [exact (glk_mono k k' R Σ c s m O sp tp lo H G)| exact Q]. Qed.

Lemma wsJ_evt : forall {A} (act : @M St A) s Q (P : machine_state -> Prop) Σ ms,
  evt psegs P ms -> (forall ms', P ms' -> JMs act s Q Σ ms') -> JMs act s Q Σ ms.
Proof. intros A act s Q P Σ ms H K. exact (@JM_evt step nexit silent MR RT St ARTM_ms MR_mat A act s Q P Σ ms H K). Qed.

(** cin (g-residue           , route (a),             's K patch): the data's chunk (RtDeflInpAX.cinpAX at
    AX) *)
Variable cin : Cl -> Z -> Z -> Prop.
(** J: the harness pieces' contracts at K (RtM2MemDefsJKB r1) and the two releases in evt form (RtM2FsEJKB) *)
Hypothesis RUNINITK : RtM2MemDefsJKB.rta_run_init_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk
  cost_rta_run_init_spec need_rta_run_init_spec chkm ffr ffheld.
(* F4 U6: deflate_step on J3, its floor in potential form (RtM2MemDefsJKB F4 r1) *)
Hypothesis DEFSTEPK : RtM2MemDefsJKB.rta_deflate_step_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown
  glk need_rta_deflate_step_spec ffr ffheld cin rpot rpb rps nmd.
Hypothesis SDONEK : RtM2MemDefsJKB.rta_stream_done_specJK step nexit silent MR RT e z addr env frame client hstk rcore rown glk
  cost_rta_stream_done_spec ffr ffheld.
Hypothesis RUNENDK : RtM2MemDefsJKB.rta_run_end_specJK step nexit silent MR RT e z env frame client hstk rcore rown glk
  cost_rta_run_end_spec ffr ffheld.
(** KFIX F2 (          s3): the run_end call's ASan trace is a SITE_TRACES row.  B: [lmb_ret_re;        ] =
    [       ;        ], W5B RT_iface's row (           pkg-both-p3-r2) *)
Lemma HTR_RE : In [(symaddr (Symbols.AsanUbsan.s_LLVMFuzzerTestOneInput + 0xa7c)); 0x85350]
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.SITE_TRACES.
Proof. RtHarnCfB.harn_row. Qed.
Hypothesis FSFREEK : RtM2FsEJKB.rta_fsfree_specJKe RT env frame ffr fsstk ffrel ffcells ffheld glk cost_rta_fsfree_spec.
Hypothesis SHCLRK : RtM2FsEJKB.rta_shclr_specJKe RT env frame client fsstk glk cost_rta_shclr_spec.

(** F4 U6: the telescoping of a fed step against the loop's invariant (the piece feeds 1 .. rem bytes) *)
Lemma u6_tel_pre : forall kb rp b ps nd W kx rem piece : Z,
  0 <= kb -> 0 <= W -> 0 <= b -> 0 <= ps -> 0 <= nd -> 1 <= piece <= rem ->
  kb + rp + (b + ps) * rem + ps + nd + W <= kx -> nd + rp + b * piece + ps <= kx.
Proof. intros. nia. Qed.
Lemma u6_tel_post : forall kb rp rp' b ps nd W kx rem piece : Z,
  0 <= b -> 0 <= ps -> 1 <= piece <= rem ->
  kb + rp + (b + ps) * rem + ps + nd + W <= kx ->
  kb + rp' + (b + ps) * (rem - piece) + ps + nd + W <= kx - (rp + b * piece + ps - rp').
Proof. intros. nia. Qed.

Section SmallJK.
Variables (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo S1 FR FK P N : Z) (pl : rt_plan)
  (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word)
  (fuelB : nat) (kb rrm : Z) (wI wSD wE wRel : Z).
Hypothesis HE0 : env c s00 m00 [] sp0 tp lo.
Hypothesis HSPB : bv_unsigned sp0 < 2 ^ 62.
Hypothesis HSP16 : bv_unsigned sp0 mod 16 = 0.
Hypothesis HLO0 : 0 <= lo.
Hypothesis HLOSP : lo + 4384 <= bv_unsigned sp0.
Hypothesis HHS : forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp0 - 1856.
(* B: the real arm's release runs at sp = FR >= sp0 - 1855, so fsstk is bounded as the callees (A: sp0 - 1632) *)
Hypothesis HFS : 0 <= fsstk /\ lo + fsstk <= bv_unsigned sp0 - 1856.
Hypothesis HS1 : S1 = Z.land (bv_unsigned sp0 - 256) (-32).
Hypothesis HFR32 : FR mod 32 = 0.
(* the real arm's frame below S1 (lfb_fb: (S1 - 1568) & -32 = S1 - 1568, S1 being 32-aligned); the fake frame and
   its shadow apart, either order *)
Hypothesis HFK : (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)).
(** r3: the harness frame is a fake-stack frame (the final theorem derives it from LFREL) *)
Hypothesis HFAKE : FK <> 0.
Lemma own_ffJ : forall s, (lo <= FR /\ FR + 1568 <= bv_unsigned sp0) \/ (ffr c s FR /\ 1568 = rta_ff_size) ->
  ffr c s FR /\ 1568 = rta_ff_size.
Proof.
  intros s [(H1 & _)|H]; [| exact H]. exfalso.
  destruct HFK as [(K0 & _)|(_ & _ & HL & _)]; [exact (HFAKE K0)| lia].
Qed.
Hypothesis HSHF : shad FR + 196 <= lo.
Hypothesis HSHL : forall x, 0 <= x < bv_unsigned sp0 -> shad x < lo.
(* B: ri_preB's 0 < P (UBSan's data-pointer test in W9l / W10l, MemDefsB r2's 0 < PE) *)
Hypothesis HP : 0 < P.
Hypothesis HN : 0 <= N.
Hypothesis HPN : P + N + 8 <= lo.
Hypothesis HLEN : length rest = Z.to_nat N.
Hypothesis HDIN : P + N <= FR \/ FR + 1568 <= P.
Hypothesis HPOK : plan_ok pl /\ iflush_ok pl.
(** r11: the real arm's release (plan_postA's real arm) *)
Hypothesis HREL : FK = 0 -> forall s1 m1, ffrel s1 m1.

(** v6 (speed): lia only on arithmetic goals (the walks' premises mix cell and arithmetic goals; a failing lia
    over this section's context costs seconds) *)
Local Ltac marith :=
  lazymatch goal with
  | |- context [Z.b2z ?b] => destruct b; cbn; lia
  | |- _ = _ => lia
  | |- _ <= _ => lia
  | |- _ < _ => lia
  | |- _ /\ _ => lia
  | |- _ <> _ => lia
  end.
(** cin (route (a)): the input in the data's chunk (ri_pre's caller gives it) *)
Hypothesis HCIN : cin c P N.
(** KFIX F1: the saved entry ra / s0 are the driver call's (B: the entry sp's 16-alignment is HSP16 above) *)
Hypothesis HENT : RtHarnCfB.harn_ent_ok rax s0x sp0.

(** J: the stream's floor at its end ([kb]), the room base, the per-site budgets (MSITE's, at the run's fuel [fuelB]) *)
Hypothesis HKB : 0 <= kb.
Hypothesis HZI : 0 <= wI.
Hypothesis HZSD : 0 <= wSD.
Hypothesis HZE : 0 <= wE.
Hypothesis HZR : 0 <= wRel.
Hypothesis HWI : forall R PL, cost_rta_run_init_spec [] pl R PL <= wI.
Hypothesis HWSD : forall r R PL total, cost_rta_stream_done_spec [] r R PL total <= wSD.
Hypothesis HWE : forall r R PL fin, cost_rta_run_end_spec [] r R PL fin <= wE.
Hypothesis HWF : forall c0 FF, cost_rta_fsfree_spec c0 [] FF <= wRel.
Hypothesis HWS : forall A, cost_rta_shclr_spec [] A <= wRel.
Hypothesis HNRI : forall R PL, need_rta_run_init_spec [] pl R PL <= hneed.
Hypothesis HNDS : forall fuel' r R PL PE Q exp p fl room, (fuel' <= fuelB)%nat ->
  Z.of_nat (length (rown r)) + need_rta_deflate_step_spec [] pl fuel' r R PL PE Q exp p fl room <= hneed.
Hypothesis HRMX : rrm + hneed <= RT_iface.LIVE_MAX.

(** the callees' sp: the frame on the real arm, the realigned sp on the fake arm *)
Definition msp : Z := if FK =? 0 then FR else S1.

(* B: lo + 2048 <= msp (A: lo <= msp, with lo <= S1 - 4096 from ri_preA): S1 >= sp0 - 287 and lo + 4384 <= sp0 *)
Lemma mgeo : 0 <= bv_unsigned sp0 < 2 ^ 62 /\ bv_unsigned sp0 - 287 <= S1 <= bv_unsigned sp0 - 256
  /\ S1 mod 32 = 0 /\ FR mod 32 = 0 /\ 0 <= FR /\ FR + 1568 <= S1 /\ lo + 2048 <= msp /\ msp <= S1 /\ msp mod 16 = 0
  /\ ((FK = 0 /\ msp = FR /\ lo <= FR)
      \/ (FK <> 0 /\ msp = S1 /\ FR + 1568 <= lo /\ 0 < FR /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR)))
  /\ bv_unsigned (wz msp) = msp.
Proof.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pcb_land32 (bv_unsigned sp0 - 256)) as L32. rewrite <- HS1 in L32.
  assert (S32 : S1 mod 32 = 0) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (SB : bv_unsigned sp0 - 287 <= S1 <= bv_unsigned sp0 - 256) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (S16 : S1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (F16 : FR mod 16 = 0) by (pose proof HFR32; Z.div_mod_to_equations; lia).
  unfold msp. destruct (Z.eqb_spec FK 0) as [K0|K0].
  - destruct HFK as [(_ & EFR)|(EFK & FR0 & _)]; [| lia].
    assert (U : bv_unsigned (wz FR) = FR) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact HFR32|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [exact F16|]. split; [left; lia| exact U].
  - destruct HFK as [(K1 & _)|(EFK & FR0 & FL & FS)]; [lia|].
    assert (U : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
    split; [lia|]. split; [lia|]. split; [exact S32|]. split; [exact HFR32|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [exact S16|].
    split; [right; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia| exact FS]| exact U].
Qed.

(** the frame and its shadow apart (A: m3a_geo's G7): on the real arm the shadow lies below lo <= FR *)
Lemma mshfr : shad FR + 196 <= FR \/ FR + 1568 <= shad FR.
Proof.
  pose proof mgeo as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ARMG & _).
  destruct ARMG as [(_ & _ & LF)|(_ & _ & _ & _ & FS)]; [left; pose proof HSHF; lia| exact FS].
Qed.

(** the bytes every call and write keeps (RtM2WholeA's wkept) *)
Definition mkept (x : Z) : Prop :=
  msp <= x \/ (FR <= x < FR + 1560) \/ (shad FR <= x < shad FR + 195) \/ (FK = 0 /\ x = shad FR + 195)
  \/ (P <= x < P + N).

Definition marm (s : St) : Prop :=
  (FK = 0 /\ FR = S1 - 1568)
  \/ (FK = FR /\ 0 < FR /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P) /\ (P + N <= shad FR \/ shad FR + 196 <= P)
      /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR)).

(* r12: the frame's footprint names the slot's cells on the fake arm; the slot held (appended) *)
Definition mhb (O : list (ptr * Z)) (s : St) (m : mem) : Prop :=
  env c s m O sp0 tp lo /\ frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR)
  /\ zfree m lo msp /\ client c s sp0 P N /\ acc psegs m P N /\ marm s /\ (FK = 0 \/ ffheld c s m FR).

(** r12: a frame step inside the harness frame and its shadow lifts to mhb's footprint *)
Lemma mm_up : forall s s' (m m' : mem), frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)] ->
  frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR).
Proof.
  intros s s' m m' F. pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  eapply L_fmono; [exact F| lia|]. intros x Hx. exact (proj1 (outside_app_fs_inv _ _ _ Hx)).
Qed.

(** r12: the slot stays held across a step inside the harness frame and its shadow (LF8, LF9) *)
Lemma mm_held : forall O O' s s' m m' (sp sp' : word) X, env c s m O sp0 tp lo -> env c s' m' O' sp' tp lo ->
  marm s -> (FK = 0 \/ ffheld c s m FR) -> frame c s s' m m' sp X ->
  (forall x, outside [(FR, FR + 1568); (shad FR, shad FR + 196)] x -> outside X x) ->
  FK = 0 \/ ffheld c s' m' FR.
Proof.
  intros O O' s s' m m' sp sp' X E E' ARM HLD F SUB.
  destruct ARM as [(K0 & _)|(EFK & FR0 & FFR & _)]; [left; exact K0|].
  destruct HLD as [K0|H]; [left; exact K0| right].
  eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E| exact E'| exact FFR| exact H| exact F|].
  intros x Hx. apply SUB. unfold rta_ff_size, rta_ff_sh in Hx. exact Hx.
Qed.

Lemma mesp : forall O s m, mhb O s m -> env c s m O (wz msp) tp lo.
Proof.
  intros O s m (E & _). pose proof mgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  eapply call_env; [exact LAWS| exact E| rewrite USP; lia].
Qed.

(** the frame's bytes below its last 8 are client memory of a call at the callees' sp *)
(** r3: a range inside the held slot is the stream home (K r2's shome) *)
Lemma mhomeJ : forall O s m, mhb O s m -> forall A n, FR <= A -> A + n <= FR + 1560 ->
  RtShomeB.shome ffr ffheld c s m A n.
Proof.
  intros O s m (_ & _ & _ & _ & _ & ARM & HLD) A n H1 H2.
  destruct ARM as [(K0 & _)|(_ & _ & FFR & _)]; [exfalso; exact (HFAKE K0)|].
  destruct HLD as [K0|HL]; [exfalso; exact (HFAKE K0)|].
  exists FR. split; [exact FFR|]. split; [exact HL|]. unfold rta_ff_size. lia.
Qed.

Lemma mcl_at : forall O s m, mhb O s m -> forall A n, FR <= A -> A + n <= FR + 1560 -> 0 <= n ->
  client c s (wz msp) A n.
Proof.
  intros O s m (E & _ & _ & _ & _ & ARM & _) A n H1 H2 H3.
  pose proof mgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)].
  - destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [| lia].
    eapply L_cown; [exact E| rewrite USP; lia| lia].
  - exact (LFC c s (wz msp) FR A n FFR H1 ltac:(unfold rta_ff_size; lia) H3).
Qed.

(** a free-stack granule's shadow byte misses the frame's first 1560 bytes (RtM2WholeA's ws_free_win, on the whole
    client part of the frame) *)
Lemma mfree_fr : forall O s m, mhb O s m -> forall a, lo <= a -> a + 8 <= msp ->
  shad a < FR \/ FR + 1560 <= shad a.
Proof.
  intros O s m HB a Ha1 Ha2. pose proof HB as (E & _ & _ & _ & _ & ARM & _).
  pose proof mgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - left. pose proof (HSHL a ltac:(lia)). lia.
  - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
    assert (EL : env c s m O (wz lo) tp lo) by (eapply call_env; [exact LAWS| exact E| rewrite UL; lia]).
    assert (CA : client c s (wz lo) a 8) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
    pose proof (LFC c s (wz lo) FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
    destruct (Z_lt_le_dec (shad a) FR) as [H|H]; [left; exact H|].
    destruct (Z_lt_le_dec (shad a) (FR + 1560)) as [H'|H']; [| right; exact H'].
    exfalso. exact (LSA c s m O (wz lo) tp lo a 8 FR 1560 a EL CA CW ltac:(lia) ltac:(lia)).
Qed.

(** an input byte's shadow byte misses the frame's first 1560 bytes (LA5) *)
Lemma min_fr : forall O s m, mhb O s m -> forall x, P <= x < P + N -> shad x < FR \/ FR + 1560 <= shad x.
Proof.
  intros O s m HB x Hx. pose proof HB as (_ & _ & _ & CL & _).
  pose proof mgeo as (SPR & SB & _ & _ & G0 & GS & GL & GU & _ & ARMG & USP).
  pose proof (mesp O s m HB) as ES.
  assert (CI : client c s (wz msp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  pose proof (mcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  destruct (Z_lt_le_dec (shad x) FR) as [H|H]; [left; exact H|].
  destruct (Z_lt_le_dec (shad x) (FR + 1560)) as [H'|H']; [| right; exact H'].
  exfalso. exact (LSA c s m O (wz msp) tp lo P N FR 1560 x ES CI CW Hx ltac:(lia)).
Qed.

(** A callee call at the callees' sp, for any footprint X inside the frame and its shadow that misses the free
    stack's and the input's shadow (RtM2WholeA's ws_call, whose X lay in [FR + 416, FR + 488)). *)
Lemma mcall : forall O O' s s' m m' X,
  mhb O s m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  (forall x, outside [sha_of FR 1568; (FR, FR + 1568)] x -> outside X x) ->
  (forall a, lo <= a -> a + 8 <= msp -> outside X (shad a)) ->
  (forall x, P <= x < P + N -> outside X (shad x)) ->
  (forall a, msp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  mhb O' s' m' /\ agree_outK X mkept m m'.
Proof.
  intros O O' s s' m m' X HB F E' XIN XFR XIN2 XRW.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (mesp O s m HB) as ES.
  pose proof (mcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz msp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (FX : frame c s s' m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F| rewrite USP; lia|]. exact XIN. }
  split.
  - split; [|split; [|split; [|split; [|split]]]].
    + eapply ret_env; [exact LAWS| exact E'| exact HE0| rewrite USP; lia|].
      eapply stk_call; [exact LAWS| | exact F| rewrite USP; exact XRW].
      rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
      exact (proj2 (stk_split psegs m lo msp (bv_unsigned sp0) ST ltac:(lia))).
    + eapply L_ftr; [exact FRA| exact (mm_up _ _ _ _ FX)].
    + intros a Ha1 Ha2 Ha3.
      eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| exact (XFR a Ha1 Ha2)|
                      exact (ZF a Ha1 Ha2 Ha3)].
    + eapply L_cfr; [exact FX| exact CL].
    + apply (acc_keep m m' P N); [| exact AC]. intros x Hx.
      eapply LSF; [exact F| exact CI| exact Hx| exact (XIN2 x Hx)].
    + split.
      * destruct ARM as [R|(EFK & FR0 & FFR & D1 & D2 & D3)]; [left; exact R|].
        right. split; [exact EFK|]. split; [exact FR0|].
        split; [exact (LFF c s s' m m' (wz msp) X FR F FFR)|]. split; [exact D1| split; [exact D2| exact D3]].
      * (* r12: the slot stays held (the call's footprint lies in the frame and its shadow) *)
        eapply (mm_held O O' s s' m m' (wz msp) (wz msp) X E E' ARM HLD F).
        assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
        assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196))
          by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
        intros x Hx. apply XIN. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
        split; [exact H2| split; [exact H1| exact I]].
  - intros x HK HO. unfold mkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pcb_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz msp) X FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K0 Hx].
      destruct ARMG as [(_ & ESP & LF)|(K1 & _)]; [| lia].
      assert (CF : client c s (wz msp) FR 1568) by (eapply L_cown; [exact E| rewrite USP; lia| lia]).
      assert (SY : shad (FR + 1560) = bv_unsigned x)
        by (replace (FR + 1560) with (FR + 8 * 195) by lia; rewrite pcb_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz msp) X FR 1568 (FR + 1560) F CF ltac:(lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** the first instance: a footprint inside the frame's first 1560 bytes *)
Lemma mcall_fr : forall O O' s s' m m' X,
  mhb O s m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X ->
  (forall a, msp <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  mhb O' s' m' /\ agree_outK X mkept m m'.
Proof.
  intros O O' s s' m m' X HB F E' HX XRW.
  eapply mcall; [exact HB| exact F| exact E'| | | | exact XRW].
  - intros x Hx. cbn [outside sha_of] in Hx. apply (ws_out_iv X FR (FR + 1560)); [exact HX| lia].
  - intros a Ha1 Ha2. apply (ws_out_iv X FR (FR + 1560)); [exact HX| exact (mfree_fr O s m HB a Ha1 Ha2)].
  - intros x Hx. apply (ws_out_iv X FR (FR + 1560)); [exact HX| exact (min_fr O s m HB x Hx)].
Qed.

(** the second instance: a footprint inside the frame's 196 shadow bytes (the releases) *)
Lemma mcall_sh : forall O O' s s' m m' X,
  mhb O s m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 196) X ->
  mhb O' s' m' /\ agree_outK X mkept m m'.
Proof.
  intros O O' s s' m m' X HB F E' HX.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  eapply mcall; [exact HB| exact F| exact E'| | | |].
  - intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX| lia].
  - intros a Ha1 Ha2. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX|].
    destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)];
      [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
  - intros x Hx. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX|].
    pose proof (wa_sh_out FR x F8 ltac:(lia)). lia.
  - intros a Ha HO. exfalso. apply HO. apply (ws_out_iv X (shad FR) (shad FR + 196)); [exact HX| lia].
Qed.

(* r12: moved up from section 5 (mrel reads it) *)
Lemma msp0_utop : forall m, stk psegs m lo (bv_unsigned sp0) -> mem_inv psegs m -> bv_unsigned sp0 <= UTOP.
Proof.
  intros m (_ & _ & H) MI. pose proof mgeo as (SPR & _).
  destruct (H (bv_unsigned sp0 - 1) ltac:(lia)) as [HW _].
  pose proof (wview_below psegs m (wa (bv_unsigned sp0 - 1)) MI HW) as HB.
  rewrite wa_unsigned in HB by lia. lia.
Qed.

(** r12: __asan_stack_free's step on the fake arm: its footprint is the frame's 196 shadow bytes and the slot's
    runtime cells.  After it the slot is released, so the walk keeps mhb's other pieces (env at sp0, the frame from
    the entry, the free stack's zero shadow) and the agreement on the kept region, not mhb itself *)
Lemma mrel : forall O O' s s' m m',
  mhb O s m -> frame c s s' m m' (wz msp) ([(shad FR, shad FR + 196)] ++ ffcells c FR) ->
  env c s' m' O' (wz msp) tp lo -> FK <> 0 ->
  env c s' m' O' sp0 tp lo
  /\ frame c s00 s' m00 m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR)
  /\ zfree m' lo msp /\ agree_outK ([(shad FR, shad FR + 196)] ++ ffcells c FR) mkept m m'.
Proof.
  intros O O' s s' m m' HB F E' K0.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (mesp O s m HB) as ES.
  pose proof (mcl_at O s m HB FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)) as CW.
  assert (CI : client c s (wz msp) P N) by (eapply L_cmono; [exact CL| rewrite USP; lia]).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  pose proof ARM as ARM'.
  destruct ARM' as [(K1 & _)|(EFK & FR0 & FFR & _)]; [exfalso; lia|].
  pose proof (msp0_utop m (L_stk _ _ _ _ _ _ _ E) (L_mi _ _ _ _ _ _ _ E)) as UT.
  (* the cells: at or above lo nothing, no shadow byte of user space (LF9) *)
  assert (OC : forall a, (lo <= a \/ (exists x, 0 <= x < UTOP /\ a = shad x)) -> outside (ffcells c FR) a).
  { intros a Ha. eapply (ffcells_out env client ffr ffcells LF9); [exact E| exact FFR|].
    destruct Ha as [H|H]; [right; right; left; exact H| right; right; right; right; exact H]. }
  assert (FCK : fcellsB ffcells c FK FR = ffcells c FR)
    by (unfold fcellsB; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
  assert (FX : frame c s s' m m' sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR)).
  { eapply L_fmono; [exact F| rewrite USP; lia|]. intros x Hx. rewrite FCK, SOF in Hx.
    destruct (outside_app_fs_inv _ _ _ Hx) as [Hx1 Hx2]. apply outside_app_fs; [| exact Hx2].
    cbn [outside] in Hx1 |- *. split; [exact (proj1 Hx1)| exact I]. }
  split; [|split; [|split]].
  - eapply ret_env; [exact LAWS| exact E'| exact HE0| rewrite USP; lia|].
    eapply stk_call; [exact LAWS| | exact F| rewrite USP].
    + rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
      exact (proj2 (stk_split psegs m lo msp (bv_unsigned sp0) ST ltac:(lia))).
    + intros a Ha HO. exfalso. apply HO. apply outside_app_fs; [cbn [outside]; split; [lia| exact I]|].
      apply OC. left. lia.
  - eapply L_ftr; [exact FRA| exact FX].
  - intros a Ha1 Ha2 Ha3.
    eapply LSFREE; [exact ES| exact F| exact Ha1| rewrite USP; exact Ha2| exact Ha3| | exact (ZF a Ha1 Ha2 Ha3)].
    apply outside_app_fs.
    + cbn [outside]. split; [| exact I]. pose proof (wa_sh_out FR a F8 ltac:(lia)). lia.
    + apply OC. right. exists a. split; [lia| reflexivity].
  - intros x HK HO. unfold mkept in HK.
    assert (XE : wa (bv_unsigned x) = x) by (unfold wa; apply Z_to_bv_bv_unsigned).
    destruct HK as [H|[H|[H|[H|H]]]].
    + eapply L_above; [exact F| rewrite USP; exact H| exact HO].
    + eapply L_ckeep; [exact F| exact CW| lia| exact HO].
    + set (y := FR + 8 * (bv_unsigned x - shad FR)).
      assert (SY : shad y = bv_unsigned x) by (unfold y; rewrite pcb_shad_add8; lia).
      pose proof (LSF c s s' m m' (wz msp) _ FR 1560 y F CW ltac:(unfold y; lia) ltac:(rewrite SY; exact HO)) as R.
      rewrite SY, XE in R. exact R.
    + destruct H as [K2 Hx]. exfalso. lia.
    + eapply L_ckeep; [exact F| exact CI| lia| exact HO].
Qed.

(** A harness write: shadow bytes of its frame (LA6), then bytes of the frame's first 1560 (own write on the real
    arm, client write on the fake arm) -- RtM2WholeA's ws_write on the whole client part of the frame. *)
Lemma mwrite : forall O s m m' Wsh Wc,
  mhb O s m -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  mhb O s m' /\ agree_outK (Wsh ++ Wc) mkept m m'.
Proof.
  intros O s m m' Wsh Wc HB MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pcb_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  (* KFIX: the slot branch only; the real arm is refuted by HFAKE *)
  assert (OWN : ffr c s FR /\ 1568 = rta_ff_size).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [exfalso; exact (HFAKE K0)| split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  destruct (LSOWN c s m m1 O sp0 tp lo FR 1568 Wsh E ltac:(lia) OWN MU1 SUB1 WM1 MI1) as [E1 F1].
  assert (F1' : frame c s s m m1 sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { eapply L_fmono; [exact F1| lia|]. intros x Hx. rewrite SOF in Hx. cbn [outside] in Hx.
    apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  assert (EF2 : env c s m' O sp0 tp lo /\ frame c s s m1 m' sp0 [sha_of FR 1568; (FR, FR + 1568)]).
  { destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
    - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_own c s m1 m' O sp0 tp lo E1 MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia| intros x _; exact I].
    - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
      pose proof (LFC c s sp0 FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
      assert (MU2' : munch [(FR, FR + 1560)] m1 m').
      { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
        apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
      destruct (L_cwr c s m1 m' O sp0 tp lo FR 1560 E1 CW MU2' WM2 MI') as [E2 F2].
      split; [exact E2|]. eapply L_fmono; [exact F2| lia|]. intros x Hx. cbn [outside sha_of] in Hx |- *. lia. }
  destruct EF2 as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)]) by (eapply L_ftr; [exact F1'| exact F2]).
  (* r12: the slot stays held (the writes lie in the frame and its shadow) *)
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (mm_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (mm_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & _)];
          [pose proof (wa_sh_out FR a F8 ltac:(lia))| pose proof (wa_sh_out FR a F8 ltac:(lia))]; lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (mfree_fr O s m HB a Ha1 Ha2). lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi. apply ws_dj_app.
      * apply (ws_dj Wsh (shad FR) (shad FR + 195)); [exact HS|].
        pose proof (wa_sh_out FR (P + i) F8 ltac:(lia)). lia.
      * apply (ws_dj Wc FR (FR + 1560)); [exact HC|].
        pose proof (min_fr O s m HB (P + i) ltac:(lia)). lia.
  - apply ao_munchK. exact MU.
Qed.

(** J: the invariant at the callees' sp (lawJ_push, no write) *)
Lemma mespJ : forall k R Σ O s m, mhb O s m -> envGk k R Σ c s m O sp0 tp lo -> envGk k R Σ c s m O (wz msp) tp lo.
Proof.
  intros k R Σ O s m HB EG. pose proof HB as (E & _).
  pose proof mgeo as (SPR & SB & _ & _ & _ & _ & GL & GU & _ & _ & USP).
  pose proof LAWS as (L_mi & _).
  pose proof (JLAWS k R) as (_ & _ & _ & J_push & _).
  eapply J_push; [exact EG| rewrite USP; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E].
Qed.

(** J: back at sp0 after a call at the callees' sp (lawJ_pop; the stack [msp, sp0) from env at sp0) *)
Lemma mretJ0 : forall k R Σ' O' s' m', env c s' m' O' sp0 tp lo -> envGk k R Σ' c s' m' O' (wz msp) tp lo ->
  envGk k R Σ' c s' m' O' sp0 tp lo.
Proof.
  intros k R Σ' O' s' m' E EG.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL0 & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (JLAWS k R) as (_ & _ & _ & _ & J_pop & _).
  eapply (J_pop Σ' c s' m' O' sp0 (wz msp) tp lo s' m' O' EG E); [rewrite USP; lia|].
  rewrite USP. pose proof (L_stk _ _ _ _ _ _ _ E) as ST.
  exact (proj2 (stk_split psegs m' lo msp (bv_unsigned sp0) ST ltac:(lia))).
Qed.

(** J: a callee's post link at the callees' sp restarts the invariant (envGJ_of_gl), back at sp0, floor lowered *)
Lemma mretJ : forall k R Σ' O' s' m', mhb O' s' m' -> glk k R Σ' c s' m' O' (wz msp) tp lo ->
  forall k', k' <= k -> envGk k' R Σ' c s' m' O' sp0 tp lo.
Proof.
  intros k R Σ' O' s' m' HB GL k' HK. pose proof HB as (E & _).
  apply (envGk_monoL k k' R Σ' c s' m' O' sp0 tp lo HK).
  exact (mretJ0 k R Σ' O' s' m' E (GzCallJB.envGJ_of_gl RT (glk k R) Σ' c s' m' O' (wz msp) tp lo GL)).
Qed.

(** J: a harness write (mwrite's shape): lawJ_sha_own, then lawJ_own_write (real arm) / lawJ_client_write (fake arm) *)
Lemma mwriteJ : forall k R Σ O s m m' Wsh Wc,
  mhb O s m -> envGk k R Σ c s m O sp0 tp lo -> munch (Wsh ++ Wc) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (fun iv => shad FR <= fst iv /\ snd iv <= shad FR + 195) Wsh ->
  Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) Wc ->
  envGk k R Σ c s m' O sp0 tp lo.
Proof.
  intros k R Σ O s m m' Wsh Wc HB EG MU WM MI' HS HC.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof (JLAWS k R) as (_ & _ & J_own & _ & _ & J_cwr & J_sha & _).
  pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
  destruct (pcb_munch_split Wsh Wc m m' MU WM MI MI') as (m1 & MU1 & MU2 & WM1 & WM2 & MI1).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  (* KFIX: the slot branch only; the real arm is refuted by HFAKE *)
  assert (OWN : ffr c s FR /\ 1568 = rta_ff_size).
  { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & _)]; [exfalso; exact (HFAKE K0)| split; [exact FFR| reflexivity]]. }
  assert (SUB1 : sub_fp Wsh [sha_of FR 1568]).
  { rewrite SOF. intros x Hx. cbn [outside] in Hx. apply (ws_out_iv Wsh (shad FR) (shad FR + 195)); [exact HS| lia]. }
  pose proof (J_sha Σ c s m m1 O sp0 tp lo FR 1568 Wsh EG ltac:(lia) OWN MU1 SUB1 WM1 MI1) as G1.
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - assert (MU2' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m1 m').
    { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
      apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
    exact (J_own Σ c s m1 m' O sp0 tp lo G1 MU2' WM2 MI').
  - destruct ARM as [(K0 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    pose proof (LFC c s sp0 FR FR 1560 FFR ltac:(lia) ltac:(unfold rta_ff_size; lia) ltac:(lia)) as CW.
    assert (MU2' : munch [(FR, FR + 1560)] m1 m').
    { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx.
      apply (ws_out_iv Wc FR (FR + 1560)); [exact HC| lia]. }
    exact (J_cwr Σ c s m1 m' O sp0 tp lo FR 1560 G1 CW MU2' WM2 MI').
Qed.

(** v6 (d2): the invariant across the harness's write of its own spill slot 48 (W9l): own stack, lawJ_own_write *)
Lemma mwrite_topJ : forall k R Σ O s m m', envGk k R Σ c s m O sp0 tp lo ->
  munch [(S1 + 48, S1 + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> envGk k R Σ c s m' O sp0 tp lo.
Proof.
  intros k R Σ O s m m' EG MU WM MI'.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof (JLAWS k R) as (_ & _ & J_own & _).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 _].
    split; [lia| exact I]. }
  exact (J_own Σ c s m m' O sp0 tp lo EG MU' WM MI').
Qed.

(** J: run_init's checked range (the run struct at FR + 32), from the arm *)
Lemma mchk_run : forall O s m, mhb O s m -> chkm c s m (wz msp) (FR + 32) RT_RUN.
Proof.
  intros O s m (E & _ & _ & _ & _ & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  apply (CHKM_R c s m (wz msp) (FR + 32) RT_RUN FR); [unfold RT_RUN; lia|].
  destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & LF & FR0 & _)].
  - left. rewrite USP. pose proof (msp0_utop m (L_stk _ _ _ _ _ _ _ E) (L_mi _ _ _ _ _ _ _ E)) as UT.
    unfold RT_RUN. lia.
  - right. destruct ARM as [(K2 & _)|(EFK & FR0' & FFR & _)]; [lia|].
    destruct HLD as [K2|HL]; [lia|]. split; [exact FFR|]. split; [exact HL|]. unfold rta_ff_size, RT_RUN. lia.
Qed.

(** v6 (d2): a harness write of its own spill slot 48 (W9l stores the frame there): own stack between the callees'
    sp and sp0, so env and the frame from the entry are kept (LA own write), the free stack's zero shadow and the
    data's shadow too (their shadows lie below lo) *)
Lemma mwrite_top : forall O s m m', mhb O s m -> munch [(S1 + 48, S1 + 56)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> mhb O s m' /\ agree_outK [(S1 + 48, S1 + 56)] mkept m m'.
Proof.
  intros O s m m' HB MU WM MI'.
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
  assert (MU' : munch ((lo, bv_unsigned sp0) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 _].
    split; [lia| exact I]. }
  destruct (L_own c s m m' O sp0 tp lo E MU' WM MI') as [E2 F2].
  assert (F12 : frame c s s m m' sp0 [sha_of FR 1568; (FR, FR + 1568)])
    by (eapply L_fmono; [exact F2| lia| intros x _; exact I]).
  assert (HLD' : FK = 0 \/ ffheld c s m' FR).
  { eapply (mm_held O O s s m m' sp0 sp0 _ E E2 ARM HLD F12).
    intros x Hx. rewrite SOF. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & _).
    split; [exact H2| split; [exact H1| exact I]]. }
  split.
  - split; [exact E2|]. split; [eapply L_ftr; [exact FRA| exact (mm_up _ _ _ _ F12)]|].
    split; [|split; [exact CL|split; [|split; [exact ARM| exact HLD']]]].
    + intros a Ha1 Ha2 Ha3. eapply zshR_munch; [exact (ZF a Ha1 Ha2 Ha3)| exact MU|]. change (Z.of_nat 1) with 1.
      pose proof (HSHL a ltac:(lia)). cbn [disjoint_from]. lia.
    + eapply acc_munch; [exact MU| | exact AC]. intros i Hi.
      pose proof (HSHL (P + i) ltac:(lia)). cbn [disjoint_from]. lia.
  - apply ao_munchK. exact MU.
Qed.

Lemma mao_tr : forall W (m1 m2 m3 : mem), agree_outK W mkept m1 m2 -> agree_outK W mkept m2 m3 ->
  agree_outK W mkept m1 m3.
Proof. intros W m1 m2 m3 H1 H2 x HK HO. rewrite (H2 x HK HO). exact (H1 x HK HO). Qed.

Lemma mao_sub : forall W W' (m m' : mem), agree_outK W mkept m m' -> (forall x, outside W' x -> outside W x) ->
  agree_outK W' mkept m m'.
Proof. intros W W' m m' H S x HK HO. exact (H x HK (S _ HO)). Qed.

(** ** 2. The harness's cells between its calls *)

Definition msv : list cell := lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x.

(** B (v6, RtM3DefsB d2): the spill slots at S1 + 48 .. S1 + 96 (slot 48 holding [w]) and the 13 saves at
    sp0 - 104 *)
Definition mtop (w : word) (m : mem) : Prop :=
  rw_cells psegs m (S1 + 48) (m3b_loc_ri FR FK w) /\ rw_cells psegs m (bv_unsigned sp0 - 104) msv.

(** the cells no call and no harness write touches until W13 (slot 48 aside: W9l writes it): the top, the frame's
    first word, the plan, the frame's shadow (byte 195 on the real arm only), the data *)
Definition mcells (w : word) (m : mem) : Prop :=
  mtop w m /\ (exists x0 : word, rw_cells psegs m FR [C8 x0]) /\ plan_cellsA m (FR + 1072) pl
  /\ rw_cells psegs m (shad FR) (firstn 195 m3b_sh_run)
  /\ (FK = 0 -> rw_cells psegs m (shad FR + 195) (skipn 195 m3b_sh_run))
  /\ ro_cells psegs m P (map C1 rest).

(** the top across an agreement / a write that misses it *)
Lemma mtop_ao {w : word} : forall W (m m' : mem), agree_outK W mkept m m' -> mtop w m ->
  disjoint_from W (S1 + 48) 48 -> disjoint_from W (bv_unsigned sp0 - 104) 104 -> mtop w m'.
Proof.
  intros W m m' AO [T1 T2] D1 D2. pose proof mgeo as (SPR & SB & _ & _ & _ & _ & _ & GU & _).
  split.
  - eapply ao_carryK; [exact AO| exact T1| |]; rewrite mloc_size; [intros x Hx; unfold mkept; left; lia| exact D1].
  - eapply ao_carryK; [exact AO| exact T2| |]; unfold msv; rewrite msv_size;
      [intros x Hx; unfold mkept; left; lia| exact D2].
Qed.

Lemma mtop_tr {w : word} : forall W (m m' : mem), mtop w m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S1 + 48) 48 -> disjoint_from W (bv_unsigned sp0 - 104) 104 -> mtop w m'.
Proof.
  intros W m m' [T1 T2] MU WM D1 D2. split.
  - eapply rw_cells_transport; [exact T1| exact MU| exact WM|]. rewrite mloc_size. exact D1.
  - eapply rw_cells_transport; [exact T2| exact MU| exact WM|]. unfold msv. rewrite msv_size. exact D2.
Qed.

(** the plan's cells across an agreement that misses them (RtM2WholeA's ws_plan_ao over mkept) *)
Lemma ws_plan_ao' : forall W (m m' : mem), agree_outK W mkept m m' -> disjoint_from W (FR + 1072) 432 ->
  plan_cellsA m (FR + 1072) pl -> plan_cellsA m' (FR + 1072) pl.
Proof using HFAKE HFK HLEN HLOSP HN HP HPN.
  intros W m m' AO D (P1 & P2 & P3 & P4 & P5).
  assert (K : forall x, FR + 1072 <= x < FR + 1072 + 432 -> mkept x) by (intros x Hx; unfold mkept; lia).
  split; [|split; [|split; [|split]]].
  - eapply ao_carryK; [exact AO| exact P1| |];
      unfold U_rt_settings_decode.settings_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - eapply ao_carryK; [exact AO| exact P2| |]; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - eapply ao_carryK; [exact AO| exact P3| |]; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply ao_carryK; [exact AO| exact (P4 k Hk)| |];
      unfold U_rt_plan_chain.step_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply ao_carryK; [exact AO| exact (P5 k Hk)| |];
      unfold U_rt_plan_chain.step_cells; cbn [cells_size csize].
    + intros x Hx. apply K. lia.
    + eapply ws_dj_sub; [exact D| lia| lia| lia].
Qed.

(** a footprint in the frame's cells [FR + 16, FR + 1072) misses every carried cell *)
Lemma mcells_ao {w : word} : forall W (m m' : mem), agree_outK W mkept m m' -> mcells w m ->
  Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) W -> mcells w m'.
Proof.
  intros W m m' AO (TOP & (x0 & HD) & PLC & SH & SH5 & DAT) HW.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof mshfr as SHA.
  split; [|split; [|split; [|split; [|split]]]].
  - eapply mtop_ao; [exact AO| exact TOP| |].
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
    + intros x Hx. unfold mkept. right; left. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ws_plan_ao'; [exact AO| | exact PLC]. apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ao_carryK; [exact AO| exact SH| |];
      (assert (E175 : Z.of_nat (cells_size (firstn 195 m3b_sh_run)) = 195) by (vm_compute; reflexivity)); rewrite E175.
    + intros x Hx. unfold mkept. right; right; left. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - intros K0. specialize (SH5 K0). eapply ao_carryK; [exact AO| exact SH5| |];
      (assert (E1 : Z.of_nat (cells_size (skipn 195 m3b_sh_run)) = 1) by (vm_compute; reflexivity)); rewrite E1.
    + intros x Hx. unfold mkept. right; right; right; left. split; [exact K0| lia].
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
  - eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite pcb_c1_size; replace (Z.of_nat (length rest)) with N by lia.
    + intros x Hx. unfold mkept. right; right; right; right. lia.
    + apply (ws_dj W (FR + 16) (FR + 1072)); [exact HW| lia].
Qed.

(** v6 (d2): the cells across W9l's write of slot 48 (the agreement off it): the slot takes the new word, every other
    cell is carried *)
Lemma mcells_top {w : word} : forall (w' : word) (m m' : mem), agree_outK [(S1 + 48, S1 + 56)] mkept m m' ->
  mcells w m -> rw_cells psegs m' (S1 + 48) [C8 w'] -> mcells w' m'.
Proof.
  intros w' m m' AO ((T1 & T2) & (x0 & HD) & PLC & SH & SH5 & DAT) C48.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof mshfr as SHA. pose proof HSHF as SHF.
  unfold m3b_loc_ri in T1.
  change [C8 w; C8 (wz FK); C8 (wz (-1 - (FR + 1120))); C8 (wz (FR + 1120)); C8 (wz (FR + 32)); C8 (wz (FR + 1072))]
    with ([C8 w] ++ [C8 (wz FK); C8 (wz (-1 - (FR + 1120))); C8 (wz (FR + 1120)); C8 (wz (FR + 32)); C8 (wz (FR + 1072))])
    in T1.
  apply rwc_app in T1. destruct T1 as [_ T1r].
  assert (T1s : rw_cells psegs m (S1 + 56)
                  [C8 (wz FK); C8 (wz (-1 - (FR + 1120))); C8 (wz (FR + 1120)); C8 (wz (FR + 32)); C8 (wz (FR + 1072))])
    by (eapply rwc_eq; [exact T1r| cbn [cells_size csize]; lia]).
  split; [split|].
  - unfold m3b_loc_ri.
    change [C8 w'; C8 (wz FK); C8 (wz (-1 - (FR + 1120))); C8 (wz (FR + 1120)); C8 (wz (FR + 32)); C8 (wz (FR + 1072))]
      with ([C8 w'] ++ [C8 (wz FK); C8 (wz (-1 - (FR + 1120))); C8 (wz (FR + 1120)); C8 (wz (FR + 32)); C8 (wz (FR + 1072))]).
    apply (rwc_join m' (S1 + 48) (S1 + 56)); [exact C48| | cbn [cells_size csize]; lia].
    eapply ao_carryK; [exact AO| exact T1s| |]; cbn [cells_size csize].
    + intros x Hx. unfold mkept. left. lia.
    + cbn [disjoint_from]. lia.
  - eapply ao_carryK; [exact AO| exact T2| |]; unfold msv; rewrite msv_size.
    + intros x Hx. unfold mkept. left. lia.
    + cbn [disjoint_from]. lia.
  - split; [|split; [|split; [|split]]].
    + exists x0. eapply ao_carryK; [exact AO| exact HD| |]; cbn [cells_size csize].
      * intros x Hx. unfold mkept. right; left. lia.
      * cbn [disjoint_from]. lia.
    + eapply ws_plan_ao'; [exact AO| cbn [disjoint_from]; lia| exact PLC].
    + eapply ao_carryK; [exact AO| exact SH| |];
        (assert (E195 : Z.of_nat (cells_size (firstn 195 m3b_sh_run)) = 195) by (vm_compute; reflexivity)); rewrite E195.
      * intros x Hx. unfold mkept. right; right; left. lia.
      * cbn [disjoint_from]. lia.
    + intros K0. specialize (SH5 K0). eapply ao_carryK; [exact AO| exact SH5| |];
        (assert (E1 : Z.of_nat (cells_size (skipn 195 m3b_sh_run)) = 1) by (vm_compute; reflexivity)); rewrite E1.
      * intros x Hx. unfold mkept. right; right; right; left. split; [exact K0| lia].
      * cbn [disjoint_from]. lia.
    + eapply ws_ao_ro; [exact AO| exact DAT| |]; rewrite pcb_c1_size; replace (Z.of_nat (length rest)) with N by lia.
      * intros x Hx. unfold mkept. right; right; right; right. lia.
      * cbn [disjoint_from]. lia.
Qed.

(** a call whose footprint lies in the run (run_init, deflate_step, run_end; stream_done's is empty) keeps mhb and
    the cells, given the run's 320 bytes writable after it *)
Lemma mrun_call {w : word} : forall O O' s s' m m' X (j : list byte),
  mhb O s m -> mcells w m -> frame c s s' m m' (wz msp) X -> env c s' m' O' (wz msp) tp lo ->
  Forall (fun iv => FR + 32 <= fst iv /\ snd iv <= FR + 352) X ->
  rw_cells psegs m' (FR + 32) [CB 320 j] ->
  mhb O' s' m' /\ mcells w m'.
Proof.
  intros O O' s s' m m' X j HB MC F E' HX J.
  assert (HX1 : Forall (fun iv => FR <= fst iv /\ snd iv <= FR + 1560) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  assert (HX2 : Forall (fun iv => FR + 16 <= fst iv /\ snd iv <= FR + 1072) X).
  { eapply Forall_impl; [| exact HX]. intros [l h]; cbn [fst snd]; lia. }
  destruct (mcall_fr O O' s s' m m' X HB F E' HX1) as [HB' AO].
  - intros a Ha HO. apply (ws_rwc_rw m' (FR + 32) [CB 320 j] J). cbn [cells_size csize].
    destruct (Z_lt_le_dec a (FR + 32)) as [L|L]; [exfalso; apply HO; apply (ws_out_iv X (FR + 32) (FR + 352)); [exact HX| lia]|].
    destruct (Z_lt_le_dec a (FR + 352)) as [L'|L']; [lia|].
    exfalso; apply HO; apply (ws_out_iv X (FR + 32) (FR + 352)); [exact HX| lia].
  - split; [exact HB'| exact (mcells_ao X m m' AO MC HX2)].
Qed.

(** the run's 40 and the plan's 54 zero shadow granules, from the frame's shadow as ri_preB has it *)
Lemma msh_split : firstn 195 m3b_sh_run =
  map C1 (firstn 4 lfb_sh_dwb) ++ map C1 (repeat z8 40) ++ map C1 (firstn 90 (skipn 44 lfb_sh_dwb))
  ++ map C1 (repeat z8 54) ++ map C1 (firstn 7 (skipn 188 lfb_sh_dwb)).
Proof. vm_compute. reflexivity. Qed.

Lemma msh_zsh : forall m, FR mod 8 = 0 -> rw_cells psegs m (shad FR) (firstn 195 m3b_sh_run) ->
  zshR psegs m (FR + 32) 40 /\ zshR psegs m (FR + 1072) 54.
Proof.
  intros m F8 H. rewrite msh_split in H.
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H40 H].
  apply rwc_app in H. destruct H as [_ H]. apply rwc_app in H. destruct H as [H54 _].
  rewrite !pcb_c1_size in H40, H54. rewrite !pcb_c1_size in H54.
  unfold zshR. split.
  - replace (shad (FR + 32)) with (shad FR + Z.of_nat (length (firstn 4 lfb_sh_dwb)))
      by (replace (FR + 32) with (FR + 8 * 4) by lia; rewrite pcb_shad_add8; vm_compute (length _); lia).
    destruct H40 as [[_ Hb] _]. rewrite ws_cells_bytes_c1 in Hb. exact Hb.
  - replace (shad (FR + 1072)) with (shad FR + Z.of_nat (length (firstn 4 lfb_sh_dwb)) + Z.of_nat (length (repeat z8 40))
                                     + Z.of_nat (length (firstn 90 (skipn 44 lfb_sh_dwb))))
      by (replace (FR + 1072) with (FR + 8 * 134) by lia; rewrite pcb_shad_add8; vm_compute (length _); lia).
    destruct H54 as [[_ Hb] _]. rewrite ws_cells_bytes_c1 in Hb. exact Hb.
Qed.

Lemma mrsha {w : word} : forall m, mcells w m -> rsha m (FR + 32) (FR + 1072).
Proof.
  intros m (_ & _ & _ & SH & _).
  pose proof mgeo as (_ & _ & _ & F32 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (msh_zsh m F8 SH) as [Z1 Z2].
  split; (split; [Z.div_mod_to_equations; lia| assumption]).
Qed.

Lemma mebindJ : forall {A B} (m : @M St A) (f : A -> @M St B) s Q Σ ms,
  JMs m s (fun a s' Σ' ms' => JMs (f a) s' Q Σ' ms') Σ ms -> JMs (e_bind e m f) s Q Σ ms.
Proof.
  intros A B m f s Q Σ ms H. destruct MON as (EB & _). rewrite (EB _ _ m f).
  eapply (JM_bind step nexit silent MR RT); [exact H| intros a s' Σ' ms' H'; exact H'].
Qed.

Lemma meretJ : forall {A} (a : A) s Q Σ ms, evt psegs (Q a s Σ) ms -> JMs (e_ret e a) s Q Σ ms.
Proof.
  intros A a s Q Σ ms H. destruct MON as (_ & ER & _). rewrite ER.
  apply (wsJ_evt _ s Q (Q a s Σ) Σ ms H). intros ms' HQ. apply JM_ret. exact HQ.
Qed.

Lemma meabortJ : forall {A} s (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop) Σ ms, JMs (e_abort e) s Q Σ ms.
Proof. intros A s Q Σ ms. destruct MON as (_ & _ & _ & EA). rewrite EA. apply JM_unr. Qed.

Lemma meunrJ : forall {A} s (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop) Σ ms, JMs (e_unr e) s Q Σ ms.
Proof. intros A s Q Σ ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply JM_unr. Qed.

(** the harness with the run [r] between its calls: mhb with the run owning [rown r], the run's core at
    R = FR + 32 (its plan at FR + 1072), its comparison source against the data at [P], its 320 bytes, the cells *)
Definition mhm (w : word) (r : mrun z) (s : St) (m : mem) : Prop :=
  mhb (rown r) s m /\ rcore r s m (FR + 32) (FR + 1072) /\ es_relA addr (m_es z r) P m (FR + 32)
  /\ es_whole (m_es z r) (map (fun b => bv_unsigned b) rest)
  /\ (exists j : list byte, rw_cells psegs m (FR + 32) [CB 320 j]) /\ m_iin z r = [] /\ mcells w m.

Lemma mlen : rlen (map (fun b => bv_unsigned b) rest) = N.
Proof using HFAKE HFK HLEN HLOSP HN HP HPN. unfold rlen. rewrite length_map. lia. Qed.

(** deflate_step(&r, Q, |p|, fl, room) from its call, to its return with mhm again *)
Lemma mds_callJ {w : word} : forall (fuel : nat) (r : mrun z) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z) (p : list Z)
    (Q Pn fl room : Z) (K : bool * mrun z -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (ra t0 t1 t2 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  rlen p = Pn -> mhm w r s m -> envGk kx rrm Σ c s m (rown r) sp0 tp lo -> nmd + rpot r + rpb * rlen p + rps <= kx ->
  (fuel <= fuelB)%nat -> frm0 fc ->
  bytes_at psegs m Q (zbytes p) -> Forall (fun x => 0 <= x < 256) p -> P <= Q -> Q + rlen p <= P + N ->
  0 <= fl <= 5 -> 1 <= room <= RT_PIECE_MAX -> rlen p <= RT_PIECE_MAX ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= Q - P ->
  (forall (res : bool * mrun z) (s' : St) (Σ' : RT_iface.rts RT) (m' : mem)
          (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (Fr' : bvmap 5 word) (fc' : bv 32),
     mhm w (snd res) s' m' -> envGk (kx - (rpot r + rpb * rlen p + rps - rpot (snd res))) rrm Σ' c s' m' (rown (snd res)) sp0 tp lo ->
     frm0 fc' ->
     zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res)) -> 0 <= zc_dtin z (m_ds z (snd res)) <= Q + rlen p - P ->
     K res s' Σ' (MS (mkR ra (wz msp) gp tp t0' t1' t2' sp0 (wz S1) a0' a1' a2' a3' a4' a5' a6' a7' s2 (wz (shad FR)) s4 s5
                       s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') Fr' (ret_pc ra) fc' None m' (seg_rom psegs))) ->
  JMs (mdeflate_step e z pl fuel r p fl room) s K Σ
    (MS (mkR ra (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz Q) (wz Pn) (wz fl) (wz room) a5 a6 a7
             s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) Fr (wz rtb_deflate_step_entry) fc None m
        (seg_rom psegs)).
Proof.
  intros fuel r s m Σ kx p Q Pn fl room K ra t0 t1 t2 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc
    HPn HM EG KXD HFU FRM QB QR HQ1 HQ2 FLR RMR PR IO DT KH. subst Pn.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  destruct HM as (HB & RC & ES & EW & J & II & MC).
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof MC as (TOP & HD & PLC & SH & SH5 & DAT).
  pose proof (HHS HDeflateStep) as HSD.
  pose proof mlen as LD.
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  eapply JM_mono.
  { apply (GzCallJ3B.call_contractJ3_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (DEFSTEPK kx rrm [] pl fuel r (FR + 32) (FR + 1072) P Q (map (fun b => bv_unsigned b) rest) p fl room
                ltac:(lia)
                ltac:(pose proof (HNDS fuel r (FR + 32) (FR + 1072) P Q (map (fun b => bv_unsigned b) rest) p fl room HFU); cbn [app]; lia))
             ra (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz Q) (wz (rlen p)) (wz fl) (wz room) a5 a6 a7
             s2 (wz (shad FR)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Fr fc m c s lo Σ).
    - exact (mespJ kx rrm Σ _ s m HB EG).
    - exact (mesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|].
      split; [exact RC|]. split; [exact ES|]. split; [exact EW|]. split; [exact PLC|]. split; [exact (proj1 HPOK)|].
      split; [rewrite ws_zbytes_map; apply ws_bytes_of_roc; exact DAT|].
      split; [apply ws_bytes_rng|].
      split; [rewrite LD; eapply L_cmono; [exact CL| rewrite USP; lia]|].
      split; [rewrite LD; exact HCIN|].
      split; [exact QB|]. split; [exact QR|]. split; [lia|]. split; [rewrite LD; lia|].
      split; [rewrite LD; unfold RT_RUN; lia|]. split; [lia|]. split; [rewrite USP, LD; lia|].
      split; [unfold RT_RUN; lia|]. split; [lia|]. split; [unfold RT_RUN; lia|].
      split; [lia|]. split; [lia|]. split; [exact FLR|]. split; [lia|]. split; [exact PR|].
      split; [exact IO|]. split; [exact DT|]. split; [exact II|]. split; [exact J|].
      split; [exact (mcl_at _ s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia) ltac:(unfold RT_RUN; lia))|].
      split; [exact (mhomeJ _ s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia))|].
      split; [lia|]. split; [split; [Z.div_mod_to_equations; lia| exact (proj2 HPOK)]|].
      split; [exact (mrsha m MC)|].
      split; [exact (mcl_at _ s m HB (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [rewrite LD; exact AC|].
      split; [rewrite USP; apply ZF; [lia| lia| Z.div_mod_to_equations; lia]|].
      (* r2 (MemDefsB): UBSan's PL / PE premises: the plan at FR + 1072 (32-aligned), the data at P > 0 *)
      split; [lia|]. split; [Z.div_mod_to_equations; lia| exact HP].
    - rewrite USP. lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros res s' Σ' ms' (POST & GLd).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC1 & ES1 & EW1 & IO1 & DT1 & II1 & [j1 J1])).
  cbn [app] in ENV1.
  destruct (mrun_call (rown r) (rown (snd res)) s s' m m1 [(FR + 32, FR + 32 + RT_RUN)] j1 HB MC FRAME1 ENV1
              ltac:(constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]) J1) as [HB1 MC1].
  pose proof (mretJ _ rrm Σ' (rown (snd res)) s' m1 HB1 GLd (kx - (rpot r + rpb * rlen p + rps - rpot (snd res)))
                ltac:(cbv beta; lia)) as EG1.
  apply KH; [| exact EG1| exact FRM1| exact IO1| exact DT1].
  split; [exact HB1|]. split; [exact RC1|]. split; [exact ES1|]. split; [exact EW1|].
  split; [exists j1; exact J1|]. split; [exact II1| exact MC1].
Qed.

(** the walks' disjointness of the frame, the spill slots and the frame's shadow (B: lmb_geom; A: lma_env) *)
Lemma mlgeom : lmb_geom (bv_unsigned (wz S1)) FR.
Proof.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof mshfr as SHA. pose proof HSHF as SHF.
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  rewrite US1. unfold lmb_geom.
  split; [lia|]. split; [exact F32|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
Qed.

Lemma mlnp : lmb_np N P.
Proof. pose proof mgeo as (SPR & _). unfold lmb_np. lia. Qed.

(** ASan's partial-granule test passes on a zero shadow byte *)
Lemma mchk4_z : forall A, lmb_chk4 z8 A.
Proof. intros A. left. reflexivity. Qed.

(** a zero shadow granule as the walks' one-cell form *)
Lemma mzsh_c1 : forall (m : mem) A, zshR psegs m A 1 -> ro_cells psegs m (shad A) [C1 z8].
Proof.
  intros m A H. unfold zshR in H. split; [cbn; tauto|]. cbn [cells_bytes cbytes app]. exact H.
Qed.

(** the zero shadow of a step slot of the plan (3 granules at FR + 1120 + 24 j) *)
Lemma mslot_zsh {w : word} : forall (m : mem) jj, mcells w m -> 0 <= jj < 8 -> zshR psegs m (FR + 1120 + 24 * jj) 3.
Proof.
  intros m jj MC Hj. pose proof MC as (_ & _ & _ & SH & _).
  pose proof mgeo as (_ & _ & _ & F32 & G0 & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (msh_zsh m F8 SH) as [_ Z54].
  pose proof (zshR_sub m (FR + 1072) 54 (Z.to_nat (6 + 3 * jj)) 3 ltac:(Z.div_mod_to_equations; lia) ltac:(lia) Z54
                ltac:(lia)) as H.
  replace (FR + 1072 + 8 * Z.of_nat (Z.to_nat (6 + 3 * jj))) with (FR + 1120 + 24 * jj) in H by lia. exact H.
Qed.

(** B: the walks read a step slot's three granules one by one (in / out zero, the flush word through ASan's
    partial-granule test [lmb_chk4]) *)
Lemma mslot_zb {w : word} : forall (m : mem) jj, mcells w m -> 0 <= jj < 8 ->
  zshR psegs m (FR + 1120 + 24 * jj) 1 /\ zshR psegs m (FR + 1120 + 24 * jj + 8) 1
  /\ ro_cells psegs m (shad (FR + 1120 + 24 * jj + 16)) [C1 z8].
Proof.
  intros m jj MC Hj. pose proof (mslot_zsh m jj MC Hj) as Z3.
  pose proof mgeo as (_ & _ & _ & F32 & G0 & _).
  assert (A8 : (FR + 1120 + 24 * jj) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (zshR_sub m _ 3 0 1 A8 ltac:(lia) Z3 ltac:(lia)) as H0.
  pose proof (zshR_sub m _ 3 1 1 A8 ltac:(lia) Z3 ltac:(lia)) as H1.
  pose proof (zshR_sub m _ 3 2 1 A8 ltac:(lia) Z3 ltac:(lia)) as H2.
  replace (FR + 1120 + 24 * jj + 8 * Z.of_nat 0) with (FR + 1120 + 24 * jj) in H0 by lia.
  replace (FR + 1120 + 24 * jj + 8 * Z.of_nat 1) with (FR + 1120 + 24 * jj + 8) in H1 by lia.
  replace (FR + 1120 + 24 * jj + 8 * Z.of_nat 2) with (FR + 1120 + 24 * jj + 16) in H2 by lia.
  split; [exact H0|]. split; [exact H1| exact (mzsh_c1 m _ H2)].
Qed.

(** ** 4. The deflate steps' loop, from deflate_step's return: the step just made ([K], its flush [FL]), the
    offset reached ([OFF]), whether an earlier step sent Z_FINISH ([fin]) (plain RtM2Mem's mem_loop) *)
Lemma memA_loopJ {w : word} : forall (fuel : nat) (Q' : mrun z * nat * bool -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (r : mrun z) (K : nat) (fin : bool) (FL OFF : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem)
    (Σ : RT_iface.rts RT) (kx : Z),
  mhm w r s m -> envGk kx rrm Σ c s m (rown r) sp0 tp lo ->
  kb + rpot r + (rpb + rps) * (N - OFF) + rps + nmd + (wSD + wE + wRel) <= kx ->
  (fuel <= fuelB)%nat -> frm0 fc ->
  0 < OFF <= N -> Z.of_nat K < OFF -> 0 <= FL < 2 ^ 31 ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= OFF ->
  (forall (r' : mrun z) (K' : nat) (fin' : bool) (FL' : Z) (s' : St) (Σ' : RT_iface.rts RT) (kx' : Z) (m' : mem)
          (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (Fr' : bvmap 5 word) (fc' : bv 32),
     mhm w r' s' m' -> envGk kx' rrm Σ' c s' m' (rown r') sp0 tp lo -> kb + rpot r' + rps + nmd + (wSD + wE + wRel) <= kx' ->
     frm0 fc' ->
     Z.of_nat K' < N -> 0 <= FL' < 2 ^ 31 ->
     zc_itout z (m_is z r') = es_off (m_es z r') -> 0 <= zc_dtin z (m_ds z r') <= N ->
     Q' (r', S K', fin' || (FL' =? 4)) s' Σ'
       (MS (mkR (wz lmb_ret_ds) (wz msp) gp tp t0' t1' t2' sp0 (wz S1) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz FL') (wz (shad FR)) (wz 4) (wz (Z.b2z fin')) (wz 1) (wz SHB) (wz N) (wz P) (wz (Z.of_nat K'))
                (wz N) t3' t4' t5' t6') Fr' (wz lmb_ret_ds) fc' None m' (seg_rom psegs))) ->
  JMs (mmem_loop e z pl fuel r (map (fun b => bv_unsigned b) rest) OFF (S K) (fin || (FL =? 4))) s Q' Σ
    (MS (mkR (wz lmb_ret_ds) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz FL) (wz (shad FR)) (wz 4) (wz (Z.b2z fin)) (wz 1) (wz SHB) (wz N) (wz P) (wz (Z.of_nat K))
             (wz OFF) t3 t4 t5 t6) Fr (wz lmb_ret_ds) fc None m (seg_rom psegs)).
Proof.
  induction fuel as [|f IH];
    intros Q' r K fin FL OFF t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m Σ kx HM EG KL HFU FRM HOFF HK HFL
      HIO HDT KH.
  { cbn [mmem_loop]. apply meunrJ. }
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof mlen as LD.
  cbn [mmem_loop]. rewrite LD.
  destruct (Z.ltb_spec OFF N) as [LT|GE].
  2:{ (* the data is used up: the loop returns *)
    apply meretJ. apply evt_done.
    assert (OFFN : OFF = N) by lia. subst OFF.
    rewrite Z.sub_diag, Z.mul_0_r in KL.
    eapply KH; [exact HM| exact EG| lia| exact FRM| lia| exact HFL| exact HIO| lia]. }
  (* a step: piece := min (N - OFF) d.in, flush := Z_FINISH on the last piece when finish_last *)
  pose proof HM as (HB & RC & ES & EW & J & II & MC).
  pose proof MC as (TOP & HD & PLC & SH & SH5 & DAT).
  destruct (mdstep_slot m (FR + 1072) pl (S K) PLC (proj1 HPOK)) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  set (st := nth (Nat.modulo (S K) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)) in *.
  assert (EST : dstep pl (S K) = st) by reflexivity. rewrite EST.
  set (piece := Z.min (N - OFF) (st_in st)).
  assert (PCR : 1 <= piece <= N - OFF) by (unfold piece; lia).
  destruct (mplan_flags m (FR + 1072) pl PLC) as [FL32 _].
  destruct TOP as [TOPL TOPS].
  destruct (mloc_rd m S1 FR FK w TOPL) as (R48 & R56 & R64 & R72 & R80 & R88).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof (Z.mod_pos_bound (Z.of_nat K + 1) (Z.of_nat (p_nd pl)) ltac:(lia)) as RJ.
  destruct (mslot_zb m ((Z.of_nat K + 1) mod Z.of_nat (p_nd pl)) MC ltac:(lia)) as (ZD0 & ZD8 & ZD16).
  (* W10l: on to deflate_step(&r, data + OFF, piece, flush, d.out) *)
  pose proof lmb_w10l_proof as W10. unfold lmb_w10l_stmt in W10.
  eapply wsJ_evt.
  { apply (W10 (wz lmb_ret_ds) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 z8
             Fr fc m FR N P (Z.of_nat K) (Z.b2z fin) FL OFF (Z.of_nat (p_nd pl)) (Z.b2z (p_finlast pl))
             (FR + 1120 + 24 * ((Z.of_nat K + 1) mod Z.of_nat (p_nd pl))) (st_in st) (st_out st) (st_flush st)).
    all: first [exact mlgeom| exact mlnp| reflexivity| marith| idtac].
    - rewrite US1. exact R88.
    - rewrite US1. exact R80.
    - rewrite US1. exact R72.
    - rewrite US1, <- mwz_neg. exact R64.
    - exact FL32.
    - eapply roc_eq; [exact SLOT| rewrite Nat2Z.inj_succ, <- Z.add_1_r; lia].
    - exact ZD0.
    - exact ZD8.
    - exact ZD16.
    - apply mchk4_z. }
  intros ms1 (a5' & a6' & ->).
  (* the model's flush and piece, as the walk computes them *)
  assert (EFL : lmb_flush (Z.b2z (p_finlast pl)) N OFF (st_in st) (st_flush st)
                = (if p_finlast pl && (OFF + piece =? N) then RZ_FINISH else st_flush st)).
  { unfold lmb_flush, lmb_piece. rewrite mflast_b2z. fold piece.
    rewrite (Z.add_comm piece OFF). reflexivity. }
  assert (EPC : lmb_piece N OFF (st_in st) = piece) by reflexivity.
  rewrite EFL, EPC.
  set (fl := if p_finlast pl && (OFF + piece =? N) then RZ_FINISH else st_flush st) in *.
  assert (FLR : 0 <= fl <= 5) by (unfold fl; destruct (p_finlast pl && (OFF + piece =? N)); unfold RZ_FINISH; lia).
  assert (LP : rlen (firstn (Z.to_nat piece) (skipn (Z.to_nat OFF) (map (fun b => bv_unsigned b) rest))) = piece).
  { apply mrlen_piece; [lia| lia| rewrite LD; lia]. }
  apply mebindJ.
  eapply (mds_callJ f r s m Σ kx _ (P + OFF) piece fl (st_out st));
    [exact LP| exact HM| exact EG|
     (rewrite LP; exact (u6_tel_pre kb (rpot r) rpb rps nmd (wSD + wE + wRel) kx (N - OFF) piece HKB ltac:(lia) HRPB HRPS
                           HNMD ltac:(lia) KL))| lia| exact FRM| | | lia| | lia| | | | | ].
  - rewrite skipn_map, firstn_map. replace (P + OFF) with (P + Z.of_nat (Z.to_nat OFF)) by lia.
    apply mpiece_bytes; [exact DAT| lia].
  - rewrite skipn_map, firstn_map. apply ws_bytes_rng.
  - rewrite LP. lia.
  - unfold RT_PIECE_MAX in *. lia.
  - rewrite LP. unfold piece, RT_PIECE_MAX in *. lia.
  - exact HIO.
  - lia.
  - intros [go r'] s1 Σ1 m1 t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b Fb fcb HM1 EG1 FRM1 IO1 DT1.
    cbn [snd] in HM1, IO1, DT1.
    rewrite ret_pc_even by (unfold lmb_ret_ds; first [lia| reflexivity]).
    cbv beta iota.
    replace (Z.of_nat K + 1) with (Z.of_nat (S K)) by lia.
    rewrite ms6_b2z.
    replace (piece + OFF) with (OFF + piece) by lia.
    change ((fin || (FL =? 4)) || (fl =? RZ_FINISH)) with ((fin || (FL =? 4)) || (fl =? 4)).
    rewrite LP in EG1.
    pose proof (u6_tel_post kb (rpot r) (rpot r') rpb rps nmd (wSD + wE + wRel) kx (N - OFF) piece HRPB HRPS
                  ltac:(lia) KL) as KL1.
    replace (N - OFF - piece) with (N - (OFF + piece)) in KL1 by lia.
    eapply IH; [exact HM1| exact EG1| exact KL1| lia| exact FRM1| lia| lia| lia| exact IO1| rewrite LP in DT1; lia| exact KH].
Qed.

(** ** 5. The exit: W13's poisoning, the frame's release on either arm, W14's return *)

Hypothesis HZ0 : zfree m00 lo (bv_unsigned sp0).

(** a call refining [mret tt] (the two releases) is a step of the machine at the same model state *)
Lemma mret_evt : forall (Q : unit -> St -> machine_state -> Prop) s ms, implM psegs (mret tt) s Q ms -> evt psegs (Q tt s) ms.
Proof. intros Q s ms H. exact H. Qed.

(** the free stack's shadow below sp0 at the return: below the callees' sp from mhb; the real frame from the shadow
    clear; the save frame [S1, sp0) from M3's entry zfree by LA1b at sp0 over the harness's frame (d5; on the fake
    arm (c) keeps the stack's shadow off the fake frame) *)
(* r12: stated over mhb's pieces it reads (env, the frame, the zero shadow, the arm), not mhb: after
   __asan_stack_free the slot is released, so mhb's held conjunct no longer holds *)
Lemma mzfree_end : forall s m, env c s m [] sp0 tp lo ->
  frame c s00 s m00 m sp0 ([sha_of FR 1568; (FR, FR + 1568)] ++ fcellsB ffcells c FK FR) -> zfree m lo msp -> marm s ->
  (FK = 0 -> rw_cells psegs m (shad FR) [CB 196 (repeat z8 196)]) ->
  zfree m lo (bv_unsigned sp0).
Proof.
  intros s m E FRA ZF ARM CLR a Ha1 Ha2 Ha3.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  destruct (Z_le_gt_dec (a + 8) msp) as [IN|OUT]; [exact (ZF a Ha1 IN Ha3)|].
  assert (AM : msp <= a) by (Z.div_mod_to_equations; lia).
  destruct (Z_lt_le_dec a S1) as [AF|AS].
  - (* the real frame: its shadow cleared *)
    destruct ARMG as [(K0 & ESP & LF)|(K1 & ESP & _)]; [| lia].
    specialize (CLR K0).
    set (k := Z.to_nat ((a - FR) / 8)).
    assert (EA : a = FR + 8 * Z.of_nat k) by (unfold k; Z.div_mod_to_equations; lia).
    assert (KB : (k < 196)%nat) by (unfold k; Z.div_mod_to_equations; lia).
    pose proof (rwc_cut m (shad FR) 196 (repeat z8 196) k 1 CLR ltac:(lia)) as C1.
    rewrite (mrep1 z8 196 k KB) in C1.
    rewrite EA. apply ws_zsh1. rewrite pcb_shad_add8. exact C1.
  - (* the save frame: LA1b at sp0 *)
    pose proof (L_stk _ _ _ _ _ _ _ E) as STK. pose proof (L_mi _ _ _ _ _ _ _ E) as MI.
    pose proof (msp0_utop m STK MI) as UT.
    eapply LSFREE; [exact HE0| exact FRA| exact Ha1| exact Ha2| exact Ha3| | exact (HZ0 a Ha1 Ha2 Ha3)].
    assert (SOF : sha_of FR 1568 = (shad FR, shad FR + 196)) by (unfold sha_of, shad; f_equal; Z.div_mod_to_equations; lia).
    assert (H1 : shad FR + 196 <= shad a).
    { pose proof (wa_sh_out FR a F8 ltac:(lia)) as H. pose proof (pcb_shad_mono FR a ltac:(lia)). lia. }
    assert (H2 : shad a < FR \/ FR + 1568 <= shad a).
    { destruct ARM as [(K0 & EFR)|(EFK & FR0 & FFR & D1 & D2 & D3)].
      - left. pose proof (HSHL a ltac:(lia)). destruct ARMG as [(_ & _ & LF)|(K1 & _)]; lia.
      - pose proof (pcb_shad_mono 0 a ltac:(lia)) as M0. pose proof (pcb_shad_lt a UTOP ltac:(lia)) as MU. lia. }
    apply outside_app_fs.
    + rewrite SOF. cbn [outside]. split; [lia| split; [lia| exact I]].
    + (* r12: the fake arm's cells: no shadow byte of user space (LF9) *)
      unfold fcellsB. destruct (Z.eqb_spec FK 0) as [K0|K0]; [exact I|].
      destruct ARM as [(K1 & _)|(EFK & FR0 & FFR & _)]; [exfalso; lia|].
      eapply (ffcells_out env client ffr ffcells LF9); [exact E| exact FFR|].
      right. right. right. right. exists a. split; [lia| reflexivity].
Qed.

(** B: the save area as W14 reads it: SP0 - 256 .. SP0 - 104 from the stack (stk_carve: the walk keeps no cells
    there), then the 13 saves at SP0 - 104 (A: 88 bytes from the top's pad at SP0 - 192) *)
Lemma mw14_cells {w : word} : forall s m, env c s m [] sp0 tp lo -> mtop w m ->
  exists (z0 : word) (jk : list byte), rw_cells psegs m (bv_unsigned sp0 - 256) ([C8 z0; CB 144 jk] ++ msv).
Proof.
  intros s m E [_ SV].
  pose proof mgeo as (SPR & SB & _).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  destruct (stk_split psegs m lo (bv_unsigned sp0 - 104) (bv_unsigned sp0) STK ltac:(lia)) as [ST1 _].
  destruct (stk_carve psegs m lo (bv_unsigned sp0 - 104) 152 ST1 ltac:(lia)) as [_ (junk & J)].
  replace (bv_unsigned sp0 - 104 - Z.of_nat 152) with (bv_unsigned sp0 - 256) in J by lia.
  destruct (ws_rwc_w8 m _ 152 junk 0 J ltac:(lia)) as [z0 Z0].
  pose proof (rwc_cut m _ 152 junk 8 144 J ltac:(lia)) as J144.
  exists z0, (firstn 144 (skipn 8 junk)).
  change ([C8 z0; CB 144 (firstn 144 (skipn 8 junk))] ++ msv)
    with ([C8 z0] ++ [CB 144 (firstn 144 (skipn 8 junk))] ++ msv).
  eapply rwc_join; [eapply rwc_eq; [exact Z0| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_join; [eapply rwc_eq; [exact J144| lia]| | cbn [cells_size csize]; reflexivity].
  eapply rwc_eq; [exact SV| lia].
Qed.

(** From run_end's return: W13, the release, W14, the harness's return (B, v6: W13 reads the fake-stack word
    back from S1 + 56, the frame is s11, and picks the release by that word; the release returns at lmb_ret_rf /
    lmb_ret_ff; earlier text: the release's return is         /        ) *)
Lemma mexitJ {w : word} : forall (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32),
  mhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo -> kb + wRel <= kx -> mcells w m -> frm0 fc ->
  evt psegs (fun ms2 => mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x
                          s8x s9x s10x s11x s ms2 /\ envGk kb rrm Σ c s (ms_mem ms2) [] sp0 tp lo)
    (MS (mkR (wz lmb_ret_re) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 s5 s6
             (wz SHB) (wz N) (wz P) s10 (wz FR) t3 t4 t5 t6) Fr (wz lmb_ret_re) fc None m (seg_rom psegs)).
Proof.
  intros s m Σ kx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10 t3 t4 t5 t6 Fr fc HB EG KXR MC FRM.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof HB as (E & FRA & ZF & CL & AC & ARM & HLD).
  pose proof MC as (TOP & [x0 HD] & PLC & SH & SH5 & DAT).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct (msh_pieces m (shad FR) SH) as (P1 & P2 & P3 & P4 & P5).
  pose proof TOP as [TOPL _].
  destruct (mloc_rd m S1 FR FK w TOPL) as (_ & R56 & _ & _ & _ & _).
  assert (UK : bv_unsigned (wz FK) = FK) by (apply unsigned_lit; destruct HFK as [(K1 & _)|(K1 & _)]; lia).
  (* W13: the run's and the plan's shadow poisoned, the frame's magic retired, the release called *)
  pose proof lmb_w13_proof as W13. unfold lmb_w13_stmt in W13.
  eapply evt_cut.
  { apply (W13 (wz lmb_ret_re) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s10
             t3 t4 t5 t6 (wz FK) x0 (repeat z8 40) (repeat z8 54) Fr fc m FR N P).
    - exact mlgeom.
    - exact mlnp.
    - rewrite UK. destruct HFK as [(K1 & _)|(K1 & _)]; [left; exact K1| right; rewrite K1; reflexivity].

    - rewrite US1. exact R56.
    - exact P2.
    - exact P4.
    - exact HD.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (m1 & -> & N40 & N54 & NHD & MU & WM & MI1).
  assert (SHL : shad FR + 196 <= lo) by exact HSHF.
  destruct (mwrite [] s m m1 [(shad FR + 4, shad FR + 44); (shad FR + 134, shad FR + 188)] [(FR, FR + 8)]
              HB MU WM MI1) as [HB1 AO1].
  { constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
  { constructor; [cbn [fst snd]; lia| constructor]. }
  pose proof (mwriteJ kx rrm Σ [] s m m1 [(shad FR + 4, shad FR + 44); (shad FR + 134, shad FR + 188)]
                [(FR, FR + 8)] HB EG MU WM MI1
                ltac:(constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]])
                ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EG1.
  pose proof mshfr as SHA.
  assert (TOP1 : mtop w m1) by (apply (mtop_tr _ m m1 TOP MU WM); cbn [disjoint_from]; lia).
  rewrite UK.
  (* the release, by arm *)
  destruct (Z.eqb_spec FK 0) as [K0|K0].
  - (* the real arm: the shadow clear (__asan_set_shadow_00) zeroes the frame's 196 shadow bytes *)
    cbv iota.
    assert (P1' : rw_cells psegs m1 (shad FR) (map C1 (firstn 4 lfb_sh_dwb))).
    { eapply rw_cells_transport; [exact P1| exact MU| exact WM|]. rewrite pcb_c1_size. vm_compute (length _).
      cbn [disjoint_from]. lia. }
    assert (P3' : rw_cells psegs m1 (shad FR + 44) (map C1 (firstn 90 (skipn 44 lfb_sh_dwb)))).
    { eapply rw_cells_transport; [exact P3| exact MU| exact WM|]. rewrite pcb_c1_size. vm_compute (length _).
      cbn [disjoint_from]. lia. }
    assert (P5' : rw_cells psegs m1 (shad FR + 188) (map C1 (firstn 7 (skipn 188 lfb_sh_dwb)))).
    { eapply rw_cells_transport; [exact P5| exact MU| exact WM|]. rewrite pcb_c1_size. vm_compute (length _).
      cbn [disjoint_from]. lia. }
    assert (P6' : rw_cells psegs m1 (shad FR + 195) (skipn 195 m3b_sh_run)).
    { eapply rw_cells_transport; [exact (SH5 K0)| exact MU| exact WM|].
      assert (E1 : Z.of_nat (cells_size (skipn 195 m3b_sh_run)) = 1) by (vm_compute; reflexivity). rewrite E1.
      cbn [disjoint_from]. lia. }
    assert (A6 : rw_cells psegs m1 (shad FR)
                   (map C1 (firstn 4 lfb_sh_dwb) ++ [CB 40 (repeat (Z_to_bv 8 (-8)) 40)]
                    ++ map C1 (firstn 90 (skipn 44 lfb_sh_dwb)) ++ [CB 54 (repeat (Z_to_bv 8 (-8)) 54)]
                    ++ map C1 (firstn 7 (skipn 188 lfb_sh_dwb)) ++ skipn 195 m3b_sh_run)).
    { apply (rwc_join m1 (shad FR) (shad FR + 4)); [exact P1'| | vm_compute (cells_size _); lia].
      apply (rwc_join m1 (shad FR + 4) (shad FR + 44)); [exact N40| | cbn [cells_size csize]; lia].
      apply (rwc_join m1 (shad FR + 44) (shad FR + 134)); [exact P3'| | vm_compute (cells_size _); lia].
      apply (rwc_join m1 (shad FR + 134) (shad FR + 188)); [exact N54| | cbn [cells_size csize]; lia].
      apply (rwc_join m1 (shad FR + 188) (shad FR + 195)); [exact P5'| exact P6'| vm_compute (cells_size _); lia]. }
    destruct (rw_cells_forget psegs m1 (shad FR) _ A6) as [j196 J196].
    assert (Z196 : cells_size (map C1 (firstn 4 lfb_sh_dwb) ++ [CB 40 (repeat (Z_to_bv 8 (-8)) 40)]
                    ++ map C1 (firstn 90 (skipn 44 lfb_sh_dwb)) ++ [CB 54 (repeat (Z_to_bv 8 (-8)) 54)]
                    ++ map C1 (firstn 7 (skipn 188 lfb_sh_dwb)) ++ skipn 195 m3b_sh_run) = 196%nat)
      by (vm_compute; reflexivity).
    rewrite Z196 in J196.
    change (wz lmb_real_free) with (wz rta_shclr_pc).
    eapply evt_cut.
    { apply (SHCLRK kx rrm [] (shad FR) ltac:(pose proof (HWS (shad FR)); lia)
               (wz lmb_ret_rf) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (shad FR)) (wz 196)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3 t4 t5 t6
               Fr fc m1 c s lo Σ).
      - exact (mesp [] s m1 HB1).
      - exact (mespJ kx rrm Σ [] s m1 HB1 EG1).
      - split; [reflexivity|]. split; [reflexivity|]. unfold rta_ff_sh.
        split; [pose proof (pcb_shad_mono 0 FR ltac:(lia)); unfold shad, SHB in *; lia|].
        split; [lia|]. split; [apply pcb_shad_mono; lia|].
        (* r9: the cleared shadow is that of the 1568 client bytes at the callees' sp (= FR on the real arm) *)
        assert (MEQ : msp = FR) by (destruct ARMG as [(_ & ESP & _)|(K1 & _)]; [exact ESP| lia]).
        rewrite USP. split; [rewrite MEQ; reflexivity|]. split; [clear - G16; Z.div_mod_to_equations; lia|].
        split; [| exists j196; exact J196].
        pose proof HB1 as (HE1 & _). eapply L_cown; [exact HE1| rewrite USP; lia| unfold rta_ff_size; lia].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 (POST & GL2).
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & CLR).
    cbv beta in E2, CLR.
    destruct (mcall_sh [] [] s s m1 m2 [(shad FR, shad FR + rta_ff_sh)] HB1 FR2 E2) as [HB2 AO2].
    { constructor; [cbn [fst snd]; unfold rta_ff_sh; lia| constructor]. }
    pose proof (mretJ0 _ rrm Σ [] s m2 (proj1 HB2) GL2) as EG2.
    assert (TOP2 : mtop w m2)
      by (apply (mtop_ao _ m1 m2 AO2 TOP1); cbn [disjoint_from]; unfold rta_ff_sh; lia).
    rewrite ret_pc_even by (unfold lmb_ret_rf; first [lia| reflexivity]).
    pose proof HB2 as (E3 & FRA3 & ZF3 & _ & _ & ARM3 & _).
    destruct (mw14_cells s m2 E3 TOP2) as (y0 & jk & W14C).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lmb_w14r_proof as W14. unfold lmb_w14r_stmt in W14.
    eapply evt_cut.
    { apply (W14 (wz lmb_ret_rf) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FK) (wz FR) t3b t4b t5b t6b
               rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk y0 Fb fcb m2 lo).
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 256) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done.
    split; [| exact (envGk_monoL (kx - cost_rta_shclr_spec [] (shad FR)) kb rrm Σ c s m2 [] sp0 tp lo
                       ltac:(pose proof (HWS (shad FR)); lia) EG2)].
    unfold mm_postB.
    (* r12: the real arm names no cells *)
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (@nil (Z * Z)).
    split; [first [reflexivity| rewrite Z_to_bv_bv_unsigned; reflexivity]|]. split; [exact FRM2|]. split; [exact E3|].
    split; [replace (fcellsB ffcells c FK FR) with (@nil (Z * Z)) in FRA3 by (unfold fcellsB; rewrite K0; reflexivity);
            exact FRA3|].
    split; [apply (mzfree_end s m2 E3 FRA3 ZF3 ARM3); intros _; unfold rta_ff_sh in CLR; exact CLR|].
    split; [exact (HREL K0 s m2)|].
    (* r11 G5: the real frame lies in the free stack *)
    split; [right; destruct ARMG as [(_ & _ & LF)|(K1 & _)]; [split; [lia| split; [lia| reflexivity]]| lia]| lia].
  - (* the fake arm: __asan_stack_free_5(FR, 1568) *)
    cbv iota.
    assert (EFK : FK = FR) by (destruct HFK as [(K1 & _)|(K1 & _)]; [lia| exact K1]).
    rewrite EFK.
    assert (FFR : ffr c s FR) by (destruct ARM as [(K1 & _)|(_ & _ & FFR & _)]; [lia| exact FFR]).
    (* r12: the slot is held at the release (the walk's invariant) *)
    assert (HLD1 : ffheld c s m1 FR).
    { pose proof HB1 as (_ & _ & _ & _ & _ & _ & H1). destruct H1 as [K1|H1]; [exfalso; lia| exact H1]. }
    change (wz lmb_fake_free) with (wz rta_fsfree_pc).
    eapply evt_cut.
    { apply (FSFREEK kx rrm c [] FR ltac:(pose proof (HWF c FR); lia)
               (wz lmb_ret_ff) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz FR) (wz 1568)
               a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FR) (wz FR) t3 t4 t5 t6
               Fr fc m1 c s lo Σ).
      - exact (mesp [] s m1 HB1).
      - exact (mespJ kx rrm Σ [] s m1 HB1 EG1).
      - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FFR| exact HLD1].
      - rewrite USP. lia.
      - rewrite USP. exact G16.
      - exact FRM. }
    intros ms2 (POST & GL2).
    destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                      & m2 & -> & FRM2 & E2 & FR2 & KP2 & REL).
    cbv beta in E2.
    (* r12: the release's footprint names the cells; the slot is released after it (mrel, not mcall_sh) *)
    destruct (mrel [] [] s s m1 m2 HB1 FR2 E2 K0) as (E3 & FRA3 & ZF3 & AO2).
    pose proof (mretJ0 _ rrm Σ [] s m2 E3 GL2) as EG2.
    assert (TOP2 : mtop w m2).
    { apply (mtop_ao _ m1 m2 AO2 TOP1).
      - apply ws_dj_app; [cbn [disjoint_from]; lia|].
        eapply (ffcells_dj env client ffr ffcells LF9); [exact (proj1 HB1)| exact FFR| lia].
      - apply ws_dj_app; [cbn [disjoint_from]; lia|].
        eapply (ffcells_dj env client ffr ffcells LF9); [exact (proj1 HB1)| exact FFR| lia]. }
    rewrite ret_pc_even by (unfold lmb_ret_ff; first [lia| reflexivity]).
    destruct (mw14_cells s m2 E3 TOP2) as (y0 & jk & W14C).
    pose proof (L_stk _ _ _ _ _ _ _ E3) as STK3.
    pose proof lmb_w14f_proof as W14. unfold lmb_w14f_stmt in W14.
    eapply evt_cut.
    { apply (W14 (wz lmb_ret_ff) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b s2 (wz (shad FR))
               s4 s5 s6 (wz SHB) (wz N) (wz P) (wz FR) (wz FR) t3b t4b t5b t6b
               rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x jk y0 Fb fcb m2 lo).
      - exact (proj1 (stk_split psegs m2 lo (bv_unsigned sp0 - 256) (bv_unsigned sp0) STK3 ltac:(lia))).
      - lia.
      - exact W14C.
      - exact (L_mi _ _ _ _ _ _ _ E3). }
    intros ms3 (-> & _).
    apply evt_done.
    split; [| exact (envGk_monoL (kx - cost_rta_fsfree_spec c [] FR) kb rrm Σ c s m2 [] sp0 tp lo
                       ltac:(pose proof (HWF c FR); lia) EG2)].
    unfold mm_postB.
    (* r12: the fake arm names the slot's cells *)
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, Fb, fcb, m2, FR, (ffcells c FR).
    assert (FCK : fcellsB ffcells c FK FR = ffcells c FR)
      by (unfold fcellsB; destruct (Z.eqb_spec FK 0); [lia| reflexivity]).
    split; [first [reflexivity| rewrite Z_to_bv_bv_unsigned; reflexivity]|]. split; [exact FRM2|]. split; [exact E3|].
    split; [rewrite FCK in FRA3; exact FRA3|].
    split; [apply (mzfree_end s m2 E3 FRA3 ZF3 ARM); intros K1; lia|].
    split; [exact REL|].
    (* r11 G5: the frame is the handed-out fake frame; r12: with its cells *)
    split; [left; split; [exact FFR| reflexivity]| lia].
Qed.

(** ** 6. stream_done, the check that every byte was compared, run_end, the exit *)

(** a call with an empty footprint (stream_done) keeps mhm *)
Lemma mread_call {w : word} : forall r s s' m m', mhm w r s m -> frame c s s' m m' (wz msp) [] ->
  env c s' m' (rown r) (wz msp) tp lo -> rcore r s' m' (FR + 32) (FR + 1072) -> mhm w r s' m'.
Proof.
  intros r s s' m m' (HB & RC & ES & EW & [j J] & II & MC) F E' RC'.
  destruct (mcall_fr (rown r) (rown r) s s' m m' [] HB F E' ltac:(constructor)) as [HB' AO].
  { intros a _ HO. exfalso. apply HO. exact I. }
  split; [exact HB'|]. split; [exact RC'|].
  split.
  { destruct (m_es z r) as [exp off| fd eb buf]; cbn [es_whole] in EW; [| contradiction].
    cbn [es_relA] in ES |- *. destruct ES as (C1 & C2 & R3).
    split; [| split; [| exact R3]].
    - eapply ao_carryK; [exact AO| exact C1| | cbn [disjoint_from]; exact I].
      cbn [cells_size csize]. intros x Hx. unfold mkept. right; left. lia.
    - eapply ao_carryK; [exact AO| exact C2| | cbn [disjoint_from]; exact I].
      cbn [cells_size csize]. intros x Hx. unfold mkept. right; left. lia. }
  split; [exact EW|].
  split; [exists j; eapply ao_carryK; [exact AO| exact J| | cbn [disjoint_from]; exact I];
          cbn [cells_size csize]; intros x Hx; unfold mkept; right; left; lia|].
  split; [exact II| exact (mcells_ao [] m m' AO MC ltac:(constructor))].
Qed.

(** From stream_done's call: stream_done, the check exp_off = len (W12), run_end, the exit.  [N7] is the length the
    registers carry (0 in the no-data path, whose W9z states it literally).  B (v6): s2 = the run, s7 = SHB, s8 = N7,
    s9 = P, s11 = the frame at the call (W10s / W11 leave them), the rest (s4 s5 s6 s10) free *)
Lemma memA_sdJ {w : word} : forall (N7 : Z) (r : mrun z) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32),
  N7 = N -> mhm w r s m -> envGk kx rrm Σ c s m (rown r) sp0 tp lo -> kb + (wSD + wE + wRel) <= kx -> frm0 fc ->
  JMs (e_bind e (mstream_done e z r N) (fun _ =>
                e_bind e (match m_es z r with
                          | MWhole _ off => if off =? N then e_ret e tt else e_abort e
                          | MFile _ _ _ => e_ret e tt
                          end)
                  (fun _ => mrun_end e z r true)))
    s (fun _ s' Σ' ms' => evt psegs (fun ms2 => mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x
                                    s4x s5x s6x s7x s8x s9x s10x s11x s' ms2
                                  /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lmb_ret_sd) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz N7) a2 a3 a4 a5 a6 a7
             (wz (FR + 32)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N7) (wz P) s10 (wz FR) t3 t4 t5 t6) Fr (wz rtb_stream_done_entry) fc
        None m (seg_rom psegs)).
Proof.
  intros N7 r s m Σ kx t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 Fr fc HN7 HM EG KX FRM. subst N7.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof HM as (HB & RC & ES & EW & J & II & MC).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  (* stream_done: reads the core *)
  apply mebindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (SDONEK kx rrm [] r (FR + 32) (FR + 1072) N ltac:(pose proof (HWSD r (FR + 32) (FR + 1072) N); lia))
             (wz lmb_ret_sd) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz N)
             a2 a3 a4 a5 a6 a7 (wz (FR + 32)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FR) t3 t4 t5 t6 Fr fc m c s lo Σ).
    - exact (mespJ kx rrm Σ _ s m HB EG).
    - exact (mesp _ s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. split; [lia|]. split; [lia|].
      split; [unfold RT_RUN; lia|]. split; [exact (proj1 (mrsha m MC))|].
      split; [exact (mcl_at _ s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia) ltac:(unfold RT_RUN; lia))|
              exact (mhomeJ _ s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia))].
    - rewrite USP. pose proof (HHS HStreamDone). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros [] s1 Σ1 ms1 (POST & GL1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  cbn [app] in ENV1.
  pose proof (mread_call r s s1 m m1 HM FRAME1 ENV1 RC1) as HM1.
  pose proof (mretJ _ rrm Σ1 (rown r) s1 m1 (proj1 HM1) GL1 (kx - wSD)
                ltac:(pose proof (HWSD r (FR + 32) (FR + 1072) N); lia)) as EG1.
  rewrite ret_pc_even by (unfold lmb_ret_sd; first [lia| reflexivity]).
  cbv beta.
  destruct HM1 as (HB1 & RC1' & ES1 & EW1 & J1 & II1 & MC1).
  (* the comparison                    mode against the data *)
  destruct (m_es z r) as [exp off| fd eb buf] eqn:EES; cbn [es_whole] in EW1; [| contradiction].
  subst exp. cbn [es_relA] in ES1. destruct ES1 as (C1 & C2 & OFFR & PE0 & PEN).
  destruct (Z.eqb_spec off N) as [OK|NO].
  2:{ apply mebindJ. apply meabortJ. }
  subst off.
  change [C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest))); C8 (wz N); C4 (wz (-1))]
    with ([C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest)))] ++ [C8 (wz N)] ++ [C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [_ C1']. apply rwc_app in C1'. destruct C1' as [OFFC _].
  (* W12: on to run_end(&r, 1) *)
  pose proof lmb_w12_proof as W12. unfold lmb_w12_stmt in W12.
  eapply wsJ_evt.
  { apply (W12 (wz lmb_ret_sd) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
             s4 s5 s6 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 FR N P); [exact mlgeom| exact mlnp|].
    eapply roc_eq; [exact (proj1 OFFC)| cbn [cells_size csize]; lia]. }
  intros ms2 ->.
  apply mebindJ. apply meretJ. apply evt_done.
  (* run_end: ends both streams, frees the buffers; the run owns nothing after it *)
  eapply JM_mono.
  { apply (GzCallJB.call_contractJ2c_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _ _
             (RUNENDK (kx - wSD) rrm [] r (FR + 32) (FR + 1072) true
                ltac:(pose proof (HWE r (FR + 32) (FR + 1072) true); lia))
             (wz lmb_ret_re) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) (wz (FR + 32))
             (wz 1) a2b a3b a4b a5b a6b a7b (wz (FR + 32)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FR)
             t3b t4b t5b t6b Fb fcb m1 c s1 lo Σ1).
    - exact (mespJ (kx - wSD) rrm Σ1 _ s1 m1 HB1 EG1).
    - exact (mesp _ s1 m1 HB1).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact RC1'|]. split; [lia|].
      split; [unfold RT_RUN; lia|]. split; [exact J1|].
      split; [split; [exact (mcl_at _ s1 m1 HB1 (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia)
                                ltac:(unfold RT_RUN; lia))| Z.div_mod_to_equations; lia]|].
      split; [exact (proj1 (mrsha m1 MC1))| exact (mhomeJ _ s1 m1 HB1 (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia))].
    (* KFIX F1 / F2: run_end's caller frame: the row [       ;        ], the chain from the frame record (B: the
       record is the save area's last two cells, mtop's second conjunct, by RtHarnCfB.sv_saves_cells) *)
    - apply (RtHarnCfB.harn_cf_uw m1 lmb_ret_re (wz msp) sp0 rax s0x);
        [unfold lmb_ret_re; exact HTR_RE| unfold lmb_ret_re; lia| exact HENT| rewrite USP; lia|
         Z.div_mod_to_equations; lia|
         exact (RtHarnCfB.sv_saves_cells m1 sp0 rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
                  (proj2 (proj1 MC1)))].
    - rewrite USP. pose proof (HHS HRunEnd). lia.
    - rewrite USP. exact G16.
    - exact FRM1. }
  intros [] s2' Σ2 ms3 (POST & GL2).
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & [j2 J2]).
  cbv beta in ENV2.
  destruct (mrun_call (rown r) [] s1 s2' m1 m2 [(FR + 32, FR + 32 + RT_ES)] j2 HB1 MC1 FRAME2 ENV2
              ltac:(constructor; [cbn [fst snd]; unfold RT_ES; lia| constructor]) J2) as [HB2 MC2].
  pose proof (mretJ _ rrm Σ2 [] s2' m2 HB2 GL2 (kx - wSD - wE)
                ltac:(pose proof (HWE r (FR + 32) (FR + 1072) true); lia)) as EG2.
  rewrite ret_pc_even by (unfold lmb_ret_re; first [lia| reflexivity]).
  exact (mexitJ s2' m2 Σ2 (kx - wSD - wE) t0c t1c t2c a0c a1c a2c a3c a4c a5c a6c a7c (wz (FR + 32)) s4 s5 s6 s10
           t3c t4c t5c t6c Fc fcc HB2 EG2 ltac:(lia) MC2 FRM2).
Qed.

(** ** 7. The closing step (Z_FINISH with no input), from deflate_step's call, then the end.  B (v6): s2 = the run,
    s7 = SHB, s8 = N7, s9 = P, s11 = the frame (W10f / W9z leave them), the rest free *)
Lemma memA_closeJ {w : word} : forall (fuel : nat) (N7 : Z) (r : mrun z) (QE room : Z)
    (t0 t1 t2 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem)
    (Σ : RT_iface.rts RT) (kx : Z),
  N7 = N -> 1 <= room <= RT_PIECE_MAX -> QE = P + N ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= N -> mhm w r s m ->
  envGk kx rrm Σ c s m (rown r) sp0 tp lo -> kb + rpot r + rps + nmd + (wSD + wE + wRel) <= kx -> (fuel <= fuelB)%nat ->
  frm0 fc ->
  JMs (e_bind e (e_bind e (mdeflate_step e z pl fuel r [] RZ_FINISH room)
                                    (fun x => match x with (_, r0) => e_ret e r0 end))
                 (fun r2 => e_bind e (mstream_done e z r2 N) (fun _ =>
                              e_bind e (match m_es z r2 with
                                        | MWhole _ off => if off =? N then e_ret e tt else e_abort e
                                        | MFile _ _ _ => e_ret e tt
                                        end)
                                (fun _ => mrun_end e z r2 true))))
    s (fun _ s' Σ' ms' => evt psegs (fun ms2 => mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x
                                    s4x s5x s6x s7x s8x s9x s10x s11x s' ms2
                                  /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lmb_ret_dsf) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz QE) (wz 0) (wz 4) (wz room) a5 a6 a7
             (wz (FR + 32)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N7) (wz P) s10 (wz FR) t3 t4 t5 t6) Fr (wz rtb_deflate_step_entry) fc
        None m (seg_rom psegs)).
Proof.
  intros fuel N7 r QE room t0 t1 t2 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 Fr fc s m Σ kx HN7 HRM HQE HIO HDT HM EG KXC HFU FRM.
  subst QE.
  apply mebindJ. apply mebindJ.
  eapply (mds_callJ fuel r s m Σ kx [] (P + N) 0 RZ_FINISH room);
    [reflexivity| exact HM| exact EG| (change (rlen (@nil Z)) with 0; lia)| exact HFU| exact FRM| | constructor| lia| | | |
                                                              | exact HIO| |].
  - unfold bytes_at. cbn [zbytes map length]. split; [lia| split; [lia| intros i Hi; lia]].
  - change (rlen (@nil Z)) with 0. lia.
  - unfold RZ_FINISH. lia.
  - exact HRM.
  - change (rlen (@nil Z)) with 0. unfold RT_PIECE_MAX. lia.
  - lia.
  - intros [go r'] s1 Σ1 m1 t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b Fb fcb HM1 EG1 FRM1 IO1 DT1.
    cbn [snd] in HM1.
    rewrite ret_pc_even by (unfold lmb_ret_dsf; first [lia| reflexivity]).
    cbv beta iota. apply meretJ. apply evt_done.
    (* W11: on to stream_done(&r, len) *)
    pose proof lmb_w11_proof as W11. unfold lmb_w11_stmt in W11.
    eapply wsJ_evt.
    { apply (W11 (wz lmb_ret_dsf) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
               s4 s5 s6 s10 (wz FR) t3b t4b t5b t6b Fb fcb m1 FR N7 P); [exact mlgeom| rewrite HN7; exact mlnp]. }
    intros ms2 ->.
    pose proof (HRPOT r') as RP'. change (rlen (@nil Z)) with 0 in EG1. cbn [snd] in EG1.
    exact (memA_sdJ N7 r' s1 m1 Σ1 _ t0b t1b t2b a2b a3b a4b a5b a6b a7b s4 s5 s6 s10 t3b t4b t5b t6b Fb fcb
             HN7 HM1 EG1 ltac:(lia) FRM1).
Qed.

(** ** 8. From run_init's call: run_init, W9l / W9z, the first step, the loop, its two exits.  B (v6): the call's
    registers are ri_preB's (ra lmb_ret_ri, s2 = the run, s7 = SHB, s8 = N, s9 = P, s11 = the frame); the frame
    below the plan is junk ([CB 1072 jf]); slot 48 holds [x48] until W9l stores the frame there *)
Lemma mmainJ : forall (fuel : nat) (s : St) (m : mem) (Σ : RT_iface.rts RT) (kx : Z)
    (t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 x48 : word) (Fr : bvmap 5 word) (fc : bv 32) (jf : list byte),
  mhb [] s m -> envGk kx rrm Σ c s m [] sp0 tp lo ->
  kb + wI + (rpmax + (rpb + rps) * N + rps + nmd) + (wSD + wE + wRel) <= kx ->
  (fuel <= fuelB)%nat -> frm0 fc -> mtop x48 m ->
  rw_cells psegs m FR [CB 1072 jf] ->
  plan_cellsA m (FR + 1072) pl -> rw_cells psegs m (shad FR) (firstn 195 m3b_sh_run) ->
  (FK = 0 -> rw_cells psegs m (shad FR + 195) (skipn 195 m3b_sh_run)) -> ro_cells psegs m P (map C1 rest) ->
  JMs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' Σ' ms' => evt psegs (fun ms2 => mm_postB env frame ffr ffrel ffcells c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x
                                    s4x s5x s6x s7x s8x s9x s10x s11x s' ms2
                                  /\ envGk kb rrm Σ' c s' (ms_mem ms2) [] sp0 tp lo) ms')
    Σ (MS (mkR (wz lmb_ret_ri) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32)) (wz (FR + 1072)) a2 a3 a4 a5 a6 a7
             (wz (FR + 32)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FR) t3 t4 t5 t6)
        Fr (wz rtb_run_init_entry) fc None m (seg_rom psegs)).
Proof.
  intros fuel s m Σ kx t0 t1 t2 a2 a3 a4 a5 a6 a7 s4 s5 s6 s10 t3 t4 t5 t6 x48 Fr fc jf HB EG KM HFU FRM TOP HDR PLC SH
    SH5 DAT.
  pose proof mgeo as (SPR & SB & S32 & F32 & G0 & GS & GL & GU & G16 & ARMG & USP).
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  assert (F8 : FR mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  pose proof mlen as LD.

  assert (HD : exists x0 : word, rw_cells psegs m FR [C8 x0]).
  { destruct (ws_rwc_w8 m FR 1072 jf 0 HDR ltac:(lia)) as [x0 H]. exists x0. eapply rwc_eq; [exact H| lia]. }
  assert (JR : rw_cells psegs m (FR + 32) [CB 320 (firstn 320 (skipn 32 jf))])
    by (eapply rwc_eq; [exact (rwc_cut m FR 1072 jf 32 320 HDR ltac:(lia))| lia]).
  assert (MC : mcells x48 m)
    by (split; [exact TOP| split; [exact HD| split; [exact PLC| split; [exact SH| split; [exact SH5| exact DAT]]]]]).
  unfold mstream_mem.
  (* run_init *)
  apply mebindJ. eapply JM_mono.
  { apply (GzCallJB.call_contractJ2_eq step nexit silent MR RT env frame _ _ _ _ _ _ _ _ _ _ _
             (RUNINITK kx rrm [] pl (FR + 32) (FR + 1072)
                ltac:(pose proof (HWI (FR + 32) (FR + 1072)); pose proof (Z.mul_nonneg_nonneg (rpb + rps) N ltac:(lia) HN); lia)
                ltac:(pose proof (HNRI (FR + 32) (FR + 1072)); cbn [length]; lia))
             (wz lmb_ret_ri) (wz msp) gp tp t0 t1 t2 sp0 (wz S1) (wz (FR + 32))
             (wz (FR + 1072)) a2 a3 a4 a5 a6 a7 (wz (FR + 32)) (wz (shad FR)) s4 s5 s6 (wz SHB) (wz N) (wz P) s10 (wz FR)
             t3 t4 t5 t6 Fr fc m c s lo Σ).
    - exact (mespJ kx rrm Σ [] s m HB EG).
    - exact (mesp [] s m HB).
    - split; [reflexivity|]. split; [reflexivity|]. split; [exists (firstn 320 (skipn 32 jf)); exact JR|].
      split; [exact PLC|]. split; [exact (proj1 HPOK)|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact (mcl_at [] s m HB (FR + 32) 320 ltac:(lia) ltac:(lia) ltac:(lia))|].
      split; [Z.div_mod_to_equations; lia|].
      split; [exact (mhomeJ [] s m HB (FR + 32) RT_RUN ltac:(lia) ltac:(unfold RT_RUN; lia))|].
      split; [exact (mrsha m MC)|].
      split; [exact (mcl_at [] s m HB (FR + 1072) 432 ltac:(lia) ltac:(lia) ltac:(lia))| exact (mchk_run [] s m HB)].
    - rewrite USP. pose proof (HHS HRunInit). lia.
    - rewrite USP. exact G16.
    - exact FRM. }
  intros r0 s1 Σ1 ms1 (POST & GL1).
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & [j0 J0])).
  cbv beta in ENV1. cbn [app] in ENV1.
  destruct (mrun_call [] (rown r0) s s1 m m1 [(FR + 32, FR + 32 + RT_RUN)] j0 HB MC FRAME1 ENV1
              ltac:(constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor]) J0) as [HB1 MC1].
  pose proof (mretJ _ rrm Σ1 (rown r0) s1 m1 HB1 GL1 (kx - wI)
                ltac:(pose proof (HWI (FR + 32) (FR + 1072)); lia)) as EG1.
  pose proof MC1 as (TOP1 & HD1 & PLC1 & SH1 & SH51 & DAT1).
  rewrite ret_pc_even by (unfold lmb_ret_ri; first [lia| reflexivity]).
  cbv beta. rewrite LD.
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_relA] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z)))] ++ [C8 (wz 0); C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  (* the owned blocks lie apart from the frame's client bytes, and below lo or above sp0 (the stack) *)
  assert (OWNA : Forall (fun iv => FR + 1560 <= fst iv \/ snd iv <= FR) (fp_of addr (rown r0))).
  { pose proof (L_csep _ _ _ _ _ _ _ FR 1560 (mesp _ s1 m1 HB1) (mcl_at _ s1 m1 HB1 FR 1560 ltac:(lia) ltac:(lia) ltac:(lia)))
      as H.
    eapply Forall_impl; [| exact H]. intros [l h]; cbn [fst snd]; lia. }
  assert (OWNS : Forall (fun iv => snd iv <= lo \/ bv_unsigned sp0 <= fst iv) (fp_of addr (rown r0)))
    by exact (L_ssep _ _ _ _ _ _ _ (proj1 HB1)).
  (* v6: the harness's writes of exp / exp_n (the run) and of slot 48 (W9l: the frame; W9z: unchanged) keep the core
     and give the comparison source over the data *)
  assert (AFTER9 : forall (m2 : mem) (w' : word),
             munch [(FR + 296, FR + 312); (S1 + 48, S1 + 56)] m1 m2 -> wmono psegs m1 m2 -> mem_inv psegs m2 ->
             rw_cells psegs m2 (FR + 296) [C8 (wz P); C8 (wz N)] -> rw_cells psegs m2 (S1 + 48) [C8 w'] ->
             mhm w' (mset_es z r0 (MWhole (map (fun b => bv_unsigned b) rest) 0)) s1 m2).
  { intros m2 w' MU WM MI CW C48.
    pose proof (L_mi _ _ _ _ _ _ _ (proj1 HB1)) as MI1.
    destruct (pcb_munch_split [(FR + 296, FR + 312)] [(S1 + 48, S1 + 56)] m1 m2 MU WM MI1 MI)
      as (mi & MUa & MUb & WMa & WMb & MIi).
    destruct (mwrite (rown r0) s1 m1 mi [] [(FR + 296, FR + 312)] HB1 MUa WMa MIi ltac:(constructor)
                ltac:(constructor; [cbn [fst snd]; lia| constructor])) as [HBi AOi].
    destruct (mwrite_top (rown r0) s1 mi m2 HBi MUb WMb MI) as [HB2 AOb].
    split; [rewrite ROE; exact HB2|].
    split.
    { apply RCE. eapply RCX; [exact RC0| exact MU| exact WM| exact MI|].
      unfold apart_iv. constructor; [| constructor; [| constructor]].
      - constructor; [cbn [fst snd]; unfold RT_ES; lia|].
        eapply Forall_impl; [| exact OWNA]. intros [l h]; cbn [fst snd]; lia.
      - constructor; [cbn [fst snd]; unfold RT_ES; lia|].
        eapply Forall_impl; [| exact OWNS]. intros [l h]; cbn [fst snd]; lia. }
    split.
    { cbn [m_es mset_es es_relA]. rewrite LD. split; [|split; [|split; [|split]]].
      - change [C8 (wz P); C8 (wz N); C8 (wz 0); C4 (wz (-1))] with ([C8 (wz P); C8 (wz N)] ++ [C8 (wz 0); C4 (wz (-1))]).
        eapply rwc_join;
          [ eapply rwc_eq; [exact CW| lia]
          | eapply rw_cells_transport; [exact C1b| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]
          | cbn [cells_size csize]; lia].
      - eapply rw_cells_transport; [exact C2| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia].
      - lia.
      - lia.
      - lia. }
    split; [cbn [m_es mset_es es_whole]; reflexivity|].
    split.
    { pose proof (rwc_cut m1 (FR + 32) 320 j0 0 264 J0 ltac:(lia)) as JA.
      pose proof (rwc_cut m1 (FR + 32) 320 j0 280 40 J0 ltac:(lia)) as JB.
      assert (JA' : rw_cells psegs m2 (FR + 32) [CB 264 (firstn 264 (skipn 0 j0))]).
      { eapply rw_cells_transport; [eapply rwc_eq; [exact JA| lia]| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]. }
      assert (JB' : rw_cells psegs m2 (FR + 312) [CB 40 (firstn 40 (skipn 280 j0))]).
      { eapply rw_cells_transport; [eapply rwc_eq; [exact JB| lia]| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]. }
      assert (J3 : rw_cells psegs m2 (FR + 32) ([CB 264 (firstn 264 (skipn 0 j0))] ++ [C8 (wz P); C8 (wz N)]
                                                 ++ [CB 40 (firstn 40 (skipn 280 j0))])).
      { apply (rwc_join m2 (FR + 32) (FR + 296)); [exact JA'| | cbn [cells_size csize]; lia].
        apply (rwc_join m2 (FR + 296) (FR + 312)); [exact CW| exact JB'| cbn [cells_size csize]; lia]. }
      destruct (rw_cells_forget psegs m2 (FR + 32) _ J3) as [jj JJ]. cbn [cells_size csize app] in JJ.
      exists jj. exact JJ. }
    split; [cbn [m_iin mset_es]; exact II0|].
    eapply (mcells_top w' mi m2 AOb); [| exact C48].
    exact (mcells_ao [(FR + 296, FR + 312)] m1 mi AOi MC1 ltac:(constructor; [cbn [fst snd]; lia| constructor])). }
  destruct fuel as [|f].
  { apply mebindJ. cbn [mmem_loop]. apply meunrJ. }
  pose proof TOP1 as [TOPL1 _].
  destruct (mloc_rd m1 S1 FR FK x48 TOPL1) as (R48 & _ & R64 & R72 & R80 & R88).
  destruct (mplan_flags m1 (FR + 1072) pl PLC1) as [FL32 FL36].
  destruct (mdstep_slot m1 (FR + 1072) pl 0 PLC1 (proj1 HPOK)) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & SF50 & NDR).
  set (st0 := nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)) in *.
  change (Z.of_nat 0) with 0 in SLOT0. rewrite Z.mod_0_l in SLOT0 by lia. rewrite Z.mul_0_r, Z.add_0_r in SLOT0.
  destruct (mslot_zb m1 0 MC1 ltac:(lia)) as (ZB0 & ZB8 & ZB16).
  rewrite Z.mul_0_r, Z.add_0_r in ZB0, ZB8, ZB16.
  destruct (Z.eq_dec N 0) as [N0|NP].
  - (* no data: no loop step; the closing step *)
    assert (WN : wz N = wz 0) by (rewrite N0; reflexivity). rewrite WN.
    pose proof lmb_w9z_proof as W9Z. unfold lmb_w9z_stmt in W9Z.
    eapply wsJ_evt.
    { apply (W9Z (wz lmb_ret_ri) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
               s4 s5 s6 s10 (wz FR) t3b t4b t5b t6b (wz 0) (wz (rlen (@nil Z))) Fb fcb m1 FR P (Z.of_nat (p_nd pl))
               (st_out st0)).
      - exact mlgeom.
      - lia.
      - lia.
      - lia.
      - eapply rwc_eq; [exact C1a| lia].
      - rewrite US1. exact R88.
      - rewrite US1. exact R80.
      - rewrite US1. exact R72.
      - exact FL36.
      - replace (FR + 1128) with (FR + 1072 + 48 + 8) by lia. exact (mslot_out _ _ _ _ _ SLOT0).
      - replace (FR + 1128) with (FR + 1120 + 8) by lia. exact ZB8.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (m2 & -> & CW & MU & WM & MI).
    rewrite <- WN in CW.
    (* W9z writes the run only: its footprint widened to AFTER9's, slot 48 kept *)
    assert (MU2 : munch [(FR + 296, FR + 312); (S1 + 48, S1 + 56)] m1 m2).
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [H1 _]. split; [exact H1| exact I]. }
    assert (C48 : rw_cells psegs m2 (S1 + 48) [C8 x48])
      by (eapply rw_cells_transport; [exact R48| exact MU| exact WM| cbn [cells_size csize disjoint_from]; lia]).
    pose proof (AFTER9 m2 x48 MU2 WM MI CW C48) as HM2.
    pose proof (mwriteJ (kx - wI) rrm Σ1 (rown r0) s1 m1 m2 [] [(FR + 296, FR + 312)] HB1 EG1 MU WM MI
                  ltac:(constructor) ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EG2.
    rewrite <- (ROE r0 (MWhole (map (fun b => bv_unsigned b) rest) 0)) in EG2.
    apply mebindJ. cbn [mmem_loop]. rewrite LD.
    replace (0 <? N) with false by (rewrite N0; reflexivity). cbv beta iota zeta.
    apply meretJ. apply evt_done. cbv beta iota.
    eapply (memA_closeJ (S f) 0 _ P (st_out st0));
      [lia| unfold RT_PIECE_MAX; lia| lia| | | exact HM2| exact EG2|
       (lazymatch goal with |- context [rpot ?x] => pose proof (HRPOT x) end; rewrite N0, Z.mul_0_r in KM; lia)| lia|
       exact FRM1].
    + cbn [m_is m_es mset_es es_off]. exact IO0.
    + cbn [m_ds mset_es]. lia.
  - (* data: W9l (slot 48 := the frame), the first step, then the loop *)
    pose proof lmb_w9l_proof as W9L. unfold lmb_w9l_stmt in W9L.
    eapply wsJ_evt.
    { apply (W9L (wz lmb_ret_ri) (wz msp) gp tp t0b t1b t2b sp0 (wz S1) a0b a1b a2b a3b a4b a5b a6b a7b
               s4 s5 s6 s10 t3b t4b t5b t6b (wz 0) (wz (rlen (@nil Z))) x48 z8 Fb fcb m1 FR N P (Z.of_nat (p_nd pl))
               (Z.b2z (p_finlast pl)) (st_in st0) (st_out st0) (st_flush st0)).
      all: first [exact mlgeom| exact mlnp| marith| idtac].
      - eapply rwc_eq; [exact C1a| lia].
      - rewrite US1. exact R48.
      - rewrite US1. exact R88.
      - rewrite US1. exact R80.
      - rewrite US1. exact R72.
      - rewrite US1, <- mwz_neg. exact R64.
      - exact FL32.
      - replace (FR + 1120) with (FR + 1072 + 48) by lia. exact SLOT0.
      - exact ZB0.
      - exact ZB8.
      - exact ZB16.
      - apply mchk4_z.
      - exact (L_mi _ _ _ _ _ _ _ (proj1 HB1)). }
    intros ms2 (a5' & a6' & m2 & -> & CW & C48 & MU & WM & MI).
    rewrite US1 in C48, MU.
    pose proof (AFTER9 m2 (wz FR) MU WM MI CW C48) as HM2.
    (* v6: W9l's write is the run's exp / exp_n and slot 48: the invariant across both (mwriteJ, mwrite_topJ) *)
    pose proof (L_mi _ _ _ _ _ _ _ (proj1 HB1)) as MIa.
    destruct (pcb_munch_split [(FR + 296, FR + 312)] [(S1 + 48, S1 + 56)] m1 m2 MU WM MIa MI)
      as (mi & MUa & MUb & WMa & WMb & MIi).
    pose proof (mwriteJ (kx - wI) rrm Σ1 (rown r0) s1 m1 mi [] [(FR + 296, FR + 312)] HB1 EG1 MUa WMa MIi
                  ltac:(constructor) ltac:(constructor; [cbn [fst snd]; lia| constructor])) as EGi.
    pose proof (mwrite_topJ (kx - wI) rrm Σ1 (rown r0) s1 mi m2 EGi MUb WMb MI) as EG2.
    rewrite <- (ROE r0 (MWhole (map (fun b => bv_unsigned b) rest) 0)) in EG2.
    apply mebindJ. cbn [mmem_loop]. rewrite LD.
    destruct (Z.ltb_spec 0 N) as [_|NN]; [| lia].
    assert (EST : dstep pl 0 = st0) by reflexivity. rewrite EST.
    set (piece := Z.min (N - 0) (st_in st0)).
    assert (PCR : 1 <= piece <= N) by (unfold piece; lia).
    assert (EFL : lmb_flush (Z.b2z (p_finlast pl)) N 0 (st_in st0) (st_flush st0)
                  = (if p_finlast pl && (0 + piece =? N) then RZ_FINISH else st_flush st0)).
    { unfold lmb_flush, lmb_piece. rewrite mflast_b2z. fold piece.
      rewrite (Z.add_comm piece 0). reflexivity. }
    assert (EPC : lmb_piece N 0 (st_in st0) = piece) by reflexivity.
    rewrite EFL, EPC.
    set (fl := if p_finlast pl && (0 + piece =? N) then RZ_FINISH else st_flush st0) in *.
    assert (FLR : 0 <= fl <= 5) by (unfold fl; destruct (p_finlast pl && (0 + piece =? N)); unfold RZ_FINISH; lia).
    assert (LP : rlen (firstn (Z.to_nat piece) (skipn (Z.to_nat 0) (map (fun b => bv_unsigned b) rest))) = piece).
    { apply mrlen_piece; [lia| lia| rewrite LD; lia]. }
    (* UBSan's data-pointer test: s6 = (P <> 0) = 1, the loop's constant *)
    assert (EP1 : Z.b2z (negb (P =? 0)) = 1) by (destruct (Z.eqb_spec P 0); [lia| reflexivity]).
    rewrite EP1.
    pose proof HM2 as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & DAT2)).
    apply mebindJ.
    eapply (mds_callJ f _ s1 m2 Σ1 (kx - wI) _ (P + 0) piece fl (st_out st0));
      [exact LP| exact HM2| exact EG2|
       (rewrite LP; lazymatch goal with |- context [rpot ?x] => pose proof (HRPOT x) end;
        apply (u6_tel_pre kb _ rpb rps nmd (wSD + wE + wRel) (kx - wI) N piece HKB ltac:(lia) HRPB HRPS HNMD ltac:(lia));
        lia)| lia| exact FRM1| | | lia| | lia| | | | | ].
    + rewrite skipn_map, firstn_map. replace (P + 0) with (P + Z.of_nat (Z.to_nat 0)) by lia.
      apply mpiece_bytes; [exact DAT2| lia].
    + rewrite skipn_map, firstn_map. apply ws_bytes_rng.
    + rewrite LP. lia.
    + unfold RT_PIECE_MAX in *. lia.
    + rewrite LP. unfold piece, RT_PIECE_MAX in *. lia.
    + cbn [m_is m_es mset_es es_off]. exact IO0.
    + cbn [m_ds mset_es]. lia.
    + intros [go r'] s3 Σ3 m3 t0c t1c t2c a0c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HM3 EG3 FRM3 IO3 DT3.
      cbn [snd] in HM3, IO3, DT3.
      rewrite ret_pc_even by (unfold lmb_ret_ds; first [lia| reflexivity]).
      cbv beta iota.
      rewrite Z.add_0_l, Z.add_0_r.
      change (false || (fl =? RZ_FINISH)) with (false || (fl =? 4)).
      rewrite LP in EG3.
      eapply (memA_loopJ f _ r' 0%nat false fl piece);
        [exact HM3| exact EG3|
         (lazymatch goal with |- context [rpot ?x + rpb * piece] => pose proof (HRPOT x) end;
          apply (u6_tel_post kb _ _ rpb rps nmd (wSD + wE + wRel) (kx - wI) N piece HRPB HRPS ltac:(lia)); lia)|
         lia| exact FRM3| lia| cbn; lia| lia| exact IO3| rewrite LP in DT3; lia|].
      (* the loop's exit: OFF = N *)
      intros r4 K4 fin4 FL4 s4' Σ4 kx4 m4 t0d t1d t2d a0d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d Fd fcd HM4 EG4 KX4
        FRM4 HK4 HFL4
        HIO4 HDT4.
      cbv beta iota.
      pose proof HM4 as (HB4 & _ & _ & _ & _ & _ & MC4).
      pose proof MC4 as (TOP4 & _ & PLC4 & _).
      pose proof TOP4 as [TOPL4 _].
      destruct (mloc_rd m4 S1 FR FK (wz FR) TOPL4) as (R48' & _ & _ & R72' & R80' & R88').
      destruct (fin4 || (FL4 =? 4)) eqn:EF.
      * (* Z_FINISH sent: W10s, on to stream_done *)
        pose proof lmb_w10s_proof as W10S. unfold lmb_w10s_stmt in W10S.
        eapply wsJ_evt.
        { apply (W10S (wz lmb_ret_ds) (wz msp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d (wz 1)
                   t3d t4d t5d t6d Fd fcd m4 FR N P (Z.of_nat K4) (Z.b2z fin4) FL4);
            first [exact mlgeom| exact mlnp| (rewrite ms6_b2z, EF; reflexivity)| (rewrite US1; exact R80')|
                   (rewrite US1; exact (proj1 R48'))| marith]. }
        intros ms5 ->.
        cbv beta iota. apply mebindJ. apply meretJ. apply evt_done. cbv beta.
        pose proof (HRPOT r4) as RP4.
        exact (memA_sdJ N r4 s4' m4 Σ4 kx4 t0d t1d t2d a2d a3d a4d a5d a6d a7d (wz 4) (wz 1) (wz 1) (wz (Z.of_nat K4 + 1))
                 t3d t4d t5d t6d Fd fcd eq_refl HM4 EG4 ltac:(lia) FRM4).
      * (* no Z_FINISH yet: W10f, the closing step *)
        apply orb_false_iff in EF. destruct EF as [EF1 EF2]. subst fin4. apply Z.eqb_neq in EF2.
        destruct (mdstep_slot m4 (FR + 1072) pl (S K4) PLC4 (proj1 HPOK)) as (SLOT4 & (SIN4 & SOUT4 & SFL4) & _ & NDR4).
        destruct (mplan_flags m4 (FR + 1072) pl PLC4) as [_ FL36'].
        pose proof (Z.mod_pos_bound (Z.of_nat K4 + 1) (Z.of_nat (p_nd pl)) ltac:(lia)) as RJ.
        destruct (mslot_zb m4 ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) MC4 ltac:(lia)) as (_ & ZB8' & _).
        pose proof lmb_w10f_proof as W10F. unfold lmb_w10f_stmt in W10F.
        eapply wsJ_evt.
        { apply (W10F (wz lmb_ret_ds) (wz msp) gp tp t0d t1d t2d sp0 (wz S1) a0d a1d a2d a3d a4d a5d a6d a7d
                   t3d t4d t5d t6d Fd fcd m4 FR N P (Z.of_nat K4) FL4 (Z.of_nat (p_nd pl))
                   (st_out (nth (Nat.modulo (S K4) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
          (* speed (         ): W10F's premise FL4 <> 4 is EF2; lia took 34 s to find it over this context *)
          all: first [exact mlgeom| exact mlnp| exact EF2| marith| idtac].
          - rewrite US1. exact R88'.
          - rewrite US1. exact R80'.
          - rewrite US1. exact R72'.
          - rewrite US1. exact (proj1 R48').
          - exact FL36'.
          - replace (FR + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 1128)
              with (FR + 1072 + 48 + 24 * (Z.of_nat (S K4) mod Z.of_nat (p_nd pl)) + 8)
              by (rewrite Nat2Z.inj_succ, <- Z.add_1_r; lia).
            eapply mslot_out. exact SLOT4.
          - replace (FR + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 1128)
              with (FR + 1120 + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 8) by lia.
            exact ZB8'. }
        intros ms5 ->.
        cbv beta iota.
        eapply (memA_closeJ (S f) N r4 (P + N) (st_out (nth (Nat.modulo (S K4) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH))));
          [reflexivity| unfold RT_PIECE_MAX; lia| reflexivity| exact HIO4| exact HDT4| exact HM4| exact EG4| exact KX4| lia|
           exact FRM4].
Qed.

End SmallJK.

(** the shadow of every address below sp lies below lo (RtM2WholeA's wa_shl_env, restated in this Section) *)
Lemma mshl_env : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pcb_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** ** 9. M2-mem on the both image at K: RtM3DefsJKB's [m2_mem_stmtJKB] (RtM3DefsB d1e's plain premises; fsstk at
    sp0 - 1856) *)
Theorem m2_memJKB : RtM3DefsJKB.m2_mem_stmtJKB step nexit silent MR RT e z env frame client hstk fsstk ffr ffrel ffcells
  ffheld glk mscost hneed cin.
Proof.
  unfold RtM3DefsJKB.m2_mem_stmtJKB.
  intros kcr rrm fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x s ms Σ
    HKC HRMX E00 AL SPB ZF00 LO0 LOSP HS FS RI CINP EG POK IFL HENT.
  destruct (MSITE pl fuel (map (fun b => bv_unsigned b) rest))
    as (wI & wSD & wE & wRel & MZI & MZSD & MZE & MZR & MSUM & MWI & MWSD & MWE & MWF & MWS).
  destruct (MNEED pl fuel) as (MNRI & MNDS).
  unfold ri_preB in RI.
  destruct RI as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s10 & x48 & t3 & t4 & t5 & t6 & Fr & fc & m
                  & S1 & FR & FK & jf & RIb).
  destruct RIb as (-> & FRM & CTX & LOSP' & SPB' & ARM & LOC & SV & HDR & PLC & SH & SH5 & DAT & LEN & HP & HN & HPN
                   & AC & CLI & E & FRA & ZF & HLD).
  destruct CTX as (C0 & C1 & C16 & ES1 & CFK & CR & CF & STK & CLO & CDYN & CSH & CSH2 & CSHD & CCELLS & CZ & MI).
  cbn [ms_mem] in EG.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (mshl_env c s m sp0 tp lo E ltac:(lia)) as SHL.
  pose proof (pcb_land32 (bv_unsigned sp0 - 256)) as L32. rewrite <- ES1 in L32.
  assert (S32 : S1 mod 32 = 0) by (rewrite L32; Z.div_mod_to_equations; lia).
  assert (SB : bv_unsigned sp0 - 287 <= S1 <= bv_unsigned sp0 - 256) by (rewrite L32; Z.div_mod_to_equations; lia).
  (* the real arm's frame: (S1 - 1568) & -32 = S1 - 1568, S1 being 32-aligned *)
  assert (FRR : FK = 0 -> FR = S1 - 1568 /\ lfb_sp FK S1 = FR).
  { intros K0. destruct (CR K0) as [EF ES]. pose proof (pcb_land32 (S1 - 1568)) as L.
    split; [| exact ES]. rewrite EF, L. Z.div_mod_to_equations. lia. }
  assert (ESP : lfb_sp FK S1 = (if FK =? 0 then FR else S1)).
  { destruct (Z.eqb_spec FK 0) as [K0|K0]; [exact (proj2 (FRR K0))| exact (proj1 (proj2 (CF K0)))]. }
  rewrite ESP in ZF |- *.
  (* the real arm's release, then the walk's own arm *)
  assert (HREL : FK = 0 -> forall s1 m1, ffrel s1 m1)
    by (intros K0; destruct ARM as [(_ & R)|(K1 & _)]; [exact R| lia]).
  (* r3 (the A K form's): the real arm would make every memory a release, which LFREL refutes *)
  assert (HFAKE : FK <> 0) by (intros K0; destruct (LFREL s) as (mz & NZ); exact (NZ (HREL K0 s mz))).
  assert (HFR32 : FR mod 32 = 0).
  { destruct (Z.eqb_spec FK 0) as [K0|K0].
    - destruct (FRR K0) as [EF _]. rewrite EF. Z.div_mod_to_equations. lia.
    - exact (proj1 (proj2 (proj2 (CF K0)))). }
  (* LF1's third conjunct is the apart form *)
  assert (HFK : (FK = 0 /\ FR = S1 - 1568)
                \/ (FK = FR /\ 0 < FR /\ FR + 1568 <= lo /\ (shad FR + 196 <= FR \/ FR + 1568 <= shad FR))).
  { destruct (Z.eqb_spec FK 0) as [K0|K0]; [left; split; [exact K0| exact (proj1 (FRR K0))]| right].
    destruct ARM as [(K1 & _)|(_ & FFR & _)]; [lia|].
    destruct (CF K0) as (EFK & _).
    destruct (LFP _ _ _ _ _ _ _ _ E FFR) as (L1 & L2 & L3). unfold rta_ff_size, rta_ff_sh in *.
    split; [lia|]. split; [lia|]. split; [lia| exact L3]. }
  assert (ARM' : (FK = 0 /\ FR = S1 - 1568)
                 \/ (FK = FR /\ 0 < FR /\ ffr c s FR /\ (P + N <= FR \/ FR + 1568 <= P)
                     /\ (P + N <= shad FR \/ shad FR + 196 <= P) /\ (FR + 1568 <= shad 0 \/ shad UTOP <= FR))).
  { destruct (Z.eqb_spec FK 0) as [K0|K0]; [left; split; [exact K0| exact (proj1 (FRR K0))]| right].
    destruct ARM as [(K1 & _)|(_ & FFR & D1 & D2 & D3)]; [lia|].
    destruct (CF K0) as (EFK & _).
    split; [lia|]. split; [lia|]. split; [exact FFR|]. split; [exact D1|]. split; [exact D2| exact D3]. }
  assert (HSHF : shad FR + 196 <= lo) by exact CSH.
  assert (HDIN : P + N <= FR \/ FR + 1568 <= P).
  { destruct (Z.eqb_spec FK 0) as [K0|K0].
    - left. destruct (FRR K0) as [_ ES]. rewrite ES in CLO. lia.
    - destruct ARM as [(K1 & _)|(_ & _ & D1 & _)]; [lia| exact D1]. }
  assert (POKI : plan_ok pl /\ iflush_ok pl) by (split; assumption).
  (* F4 U6: the telescoped floor's data length is N *)
  assert (RLN : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  rewrite RLN in MSUM.
  (* speed (         ): the premises mmainJ leaves after eassumption are mhb, mtop and three arithmetic goals (the
     budget's floor and sum, the fuel bound); lia runs only on those, after the cell goals are closed *)
  eapply (mmainJ c s00 m00 sp0 gp tp lo S1 FR FK P N pl rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x
            fuel (kcr - mscost pl fuel (map (fun b => bv_unsigned b) rest)) rrm wI wSD wE wRel);
    try eassumption.
  all: try (unfold mhb; split; [exact E|]; split; [exact FRA|]; split; [exact ZF|]; split; [exact CLI|];
            split; [exact AC|]; split; [exact ARM'| exact HLD]).
  all: try (unfold mtop; split; [exact LOC| exact SV]).
  all: lia.
Qed.

End MemJK.
