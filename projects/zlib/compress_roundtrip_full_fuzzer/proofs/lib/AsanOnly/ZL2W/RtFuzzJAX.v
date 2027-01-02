(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*             (v6 asan build): the callee-stack premises name the v6 floor sp - 1792 (RtM3DefsA 5e11f82f m3A_stmt, DrvCallA rfuzz_one_stmtA); 1632 before. *)
(** * ZL2W.RtFuzzJAX — the K -> J assembly (g-residue,           ; FUZZJ, my part).  NEW.
    [rfuzz_one_stmtJ2] is DrvFuzzA's [rfuzz_one_stmtJ] (      's kfix-f1-r1 form, with F1's two entry conjuncts)
    restated at its own ghost Σ (model finding F3,                   s2):
    - envAX's body AT Σ ([envAXS .. Σ]) in place of envX (whose witness is not Σ);
    - three conjuncts the harness's runtime calls need, as the   's 11-09        s4        has it ("M3 takes glk
      FUZZ_COST"): [rt_vsh Σ = []] (the ceiling, by RT_iface.rt_ceil_nil), [FUZZ_COST <= rt_credit Σ] and
      [length (rt_live Σ) <= 10] (the driver's TLOOP bound).
    Everything else is rfuzz_one_stmtJ's text; its post is unchanged.
    [fuzzJ2_of_m3AJK]: RtM3DefsJK.m3A_stmtJK at AX (env envAX, link RtEnvAXLawsJK2.glk2, cin cinpAX) gives it at
    kcr := rt_credit Σ and rrm := length (rt_live Σ), with Section hypotheses:
    - the cost table's two facts: HC (hcost <= FUZZ_COST below the 2^29 input cap), HN (hneed <= 54);
    - the runtime facts AF, ART_live_ff_apart (DrvCallA's) and ART_fr_nil (frames fixed by memory up to order, so an
      empty frame list is:               s2's RTC fact).
    The post is rebased from the JM's ghost onto glk2's witness at the return (JM_rebase, by GH_move). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Tac ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM3DefsA
  AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX AsanOnly.ZL2W.DrvCallA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvEnvA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvFuzzA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.GzCallJ
  AsanOnly.ZL2W.RtEnvAXLawsJK AsanOnly.ZL2W.RtEnvAXLawsJK2 AsanOnly.ZL2W.RtM3DefsJK AsanOnly.ZL2W.RtDeflInpAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtHarnCf.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.
Local Notation wz := (Z_to_bv 64).

Section FuzzJAX.
Context {St ptr : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable RT : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sig.
Hypothesis AF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.art_facts RT.
Variable rt_ff5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z.
Variable rt_slot5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z ->
  Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Z -> Z.
Variable rt_allowB : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.

Local Notation envX := (envAX (St := St) addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
                          (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil
                            RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation envXS := (envAXS (St := St) addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
                           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil
                             RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvAXLawsJK2.glk2 (St := St) RT addr
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)
                           (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT)
                             (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil
                             RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** ** 1. The J FUZZ statement at its own ghost (F3) *)
Definition rfuzz_one_stmtJ2 : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : rcX) (s : St) (lo D SZ : Z) (bs : list byte) (Σ :
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT),
  (* F3: envAX's body at the call's own ghost Σ (was envX, whose witness is not Σ) *)
  envXS Σ c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4320 <= bv_unsigned sp ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned sp - 1792) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1792) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1792 ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1792 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> payload_at c D SZ ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X <= lo ->
    bv_unsigned sp <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil RT Σ ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [] -> rt_ff5 Σ =
    rcX_ff c ->
  (* F3: the ceiling, the harness's credit and its live room (the driver's TLOOP, W5D/A/D_trdefs l.208-209) *)
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_vsh RT Σ = [] ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ ->
  Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)) <=
    10 ->
  SZ <= 2 ^ 29 ->
  bv_unsigned ra = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.e_fuzz_ret ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp)
    (bv_unsigned s0) ->
  JM step nexit silent MR RT (rt_fuzz_one e z fuel (map (fun b => bv_unsigned b) bs)) s
    (fun r s' Σ' ms' =>
       m3_postA envX frameAX ffrAX (@ffrelAX St
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)) ffcellsAX
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' ms'
       /\ fz_ghostJ RT c lo Σ' ms'
       (*        (          s2): the harness spends at most FUZZ_COST and leaves no more live blocks *)
       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ -
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST <=
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ'
       /\ (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ') <=
         length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ))%nat)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz rta_entry_entry) fc None m (seg_rom psegs)).

(** ** 2. A JM post read at another ghost of the same accounting (GzCallJ.GHeq) holds at the JM's own *)
Lemma JM_rebase : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s (P : A -> St ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT -> machine_state -> Prop) Σ
  ms,
  JM step nexit silent MR RT act s
    (fun a s' Σ' ms' => exists Σw, GzCallJ.GHeq RT Σ' Σw /\ P a s' Σw ms') Σ ms ->
  JM step nexit silent MR RT act s P Σ ms.
Proof.
  intros A act s P Σ ms H c HG. eapply J_mono; [exact (H c HG)|].
  intros a s' c' (Σ' & ms' & HG' & Σw & (EA & HM) & HP). exists Σw, ms'. split; [| exact HP].
  eapply GH_move; [exact EA| exact HM| exact HG'].
Qed.

(** ** 3. The assembly *)
Variable hcost : nat -> list Z -> Z.
Variable hneed : Z.
Hypothesis M3 : RtM3DefsJK.m3A_stmtJK step nexit silent MR RT e z envX frameAX clientAX cstk hstk fcstk fsstk ffrAX
  (@ffreshAX St (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT) rt_ff5)
  (@ffrelAX St (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT)) ffcellsAX glk2X
    hcost hneed RtDeflInpAX.cinpAX.
(** the cost table's two facts (mine) *)
Hypothesis HC : forall (fuel : nat) (d : list Z), Z.of_nat (length d) <= 2 ^ 29 ->
  hcost fuel d <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.D_libiface.FUZZ_COST.
Hypothesis HN : hneed <= 54.
(** the runtime facts: DrvCallA's slot apartness, and the empty frame list fixed by memory *)
Hypothesis ART_live_ff_apart : forall Σ m p n f,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m -> In (p, n)
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Hypothesis ART_fr_nil : forall (Σ Σ' :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rts RT) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.ART RT Σ' m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ' = [] ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_frames RT Σ = [].

Theorem fuzzJ2_of_m3AJK : rfuzz_one_stmtJ2.
Proof using St ptr e z addr RT AF rt_ff5 rt_slot5 rt_cstatic rt_flag5 rt_allowB cstk hstk fcstk fsstk step nexit silent MR hcost hneed M3 HC HN ART_live_ff_apart ART_fr_nil.
  intros fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ
    bs Σ EXS FC AL SPB L0 L4 CST HST FST SST D0 S0 DL RO LEN PA ART0 W0 SC FR F5 VS CR LV CAP29 RA0 FPS.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_ceil_nil RT Σ VS) as
    CE.
  assert (EN : envX c s m [] sp tp lo) by (exists Σ; exact EXS).
  pose proof EXS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & INC & _).
  assert (LB : Z.of_nat (length (map (fun b => bv_unsigned b) bs)) <= 2 ^ 29).
  { rewrite length_map, LEN, Z2Nat.id by lia. exact CAP29. }
  pose proof (HC fuel (map (fun b => bv_unsigned b) bs) LB) as HCK.
  apply JM_rebase. eapply JM_mono.
  { apply (M3 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_credit RT Σ)
    (Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.rt_live RT Σ)))
    fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6
             a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo D SZ bs Σ).
    - lia.
    - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.LIVE_MAX. lia.
    - exact EN.
    - exists Σ. split; [| apply GzCallJ.GHeq_refl].
      unfold RtEnvAXLawsJK2.glk2, RtEnvAXLawsJK.glk.
      split; [split; [exact EXS| split; [lia| cbn [length]; lia]]| exact CE].
    - exact FC.
    - exact AL.
    - exact SPB.
    - exact L0.
    - exact L4.
    - exact CST.
    - exact HST.
    - exact FST.
    - exact SST.
    - exact D0.
    - exact S0.
    - exact DL.
    - exact RO.
    - exact LEN.
    - destruct PA as [IN|(E & HD)].
      + eapply client_of_envAX; [exact EN| exact IN| lia| lia| lia].
      + subst SZ. eapply client_empty; [exact EN| exact HD| lia].
    - unfold RtDeflInpAX.cinpAX. destruct PA as [IN|(E & HD)].
      + left. exists D, SZ. split; [exact IN| lia].
      + right. split; [exact E| exact HD].
    - destruct PA as [IN|(E & HD)].
      + apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.af_acc_live RT AF
        Σ m D SZ ART0 (INC (D, SZ) ltac:(cbn [map app]; exact IN)))).
      + subst SZ. apply acc_zero.
    - intros a H1 H2 H3. apply acc8_zshR; [exact H3|].
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.af_acc_stack RT AF Σ m a 8
        ART0); unfold STACK_WIN_X,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.RT_iface.STACK_WIN in *; lia.
    - exists (rcX_ff c). split.
      + split; [reflexivity| exists Σ; split; [exact ART0| split; [exact FR| exact F5]]].
      + eapply ff_sep_of_envAX; [exact ART_live_ff_apart| exact EN| exact PA| exact S0].
    - exact CAP29.
    - unfold RtHarnCf.harn_ent_ok. split; [rewrite RA0; reflexivity|]. split; [exact FPS|]. rewrite <- CE. exact SC. }
  (* the post: m3_postA as it is; the ghost facts at glk2's witness *)
  intros r s' Σ' ms' (MP & Σw & G & GH). exists Σw. split; [exact GH|]. split; [exact MP|].
  destruct MP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m' & F0 & FCs
                  & -> & _ & _ & _ & _ & REL & _).
  cbn [ms_mem] in G |- *.
  unfold RtEnvAXLawsJK2.glk2, RtEnvAXLawsJK.glk in G.
  destruct G as ((GX & GC & GL) & _).
  destruct GX as (AR2 & _ & _ & _ & _ & W2 & LC2 & _ & _ & INC2 & _).
  destruct REL as (Σr & ARr & FRr).
  split; [| split; [lia| cbn [length] in GL; lia]].
  unfold fz_ghostJ.
  split; [exact AR2|].
  split; [intros x Hx; apply INC2; cbn [map app]; exact Hx|].
  split; [exact (ART_fr_nil Σw Σr m' AR2 ARr FRr)|].
  split; [exact W2| exact LC2].
Qed.
End FuzzJAX.
