(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3DefsPKB — NEW, STATEMENT ONLY (       ,           ; the B plan chain's K forms,           s3 and
                        s3): the plan part's statement at K on the both image, RtM3DefsJK's plan part (plan_postK,
      plan_postK_A, plan_chain_stmtJK) over RtM3DefsPB:
      - [plan_postKB]: RtM3DefsPB.plan_postB word for word, with the cursor's input range [P, P + N) in [cin] (the
        data's chunk) appended, as plan_postK appends it to plan_postA; [plan_postKB_B] drops it;
      - [plan_chain_stmtJKB]: plan_chain_stmtB budget-indexed as plan_chain_stmtJK indexes plan_chain_stmtA: a credit
        floor [kcr] and a room base [rrm], [pcost <= kcr], the ghost invariant [envGk kcr rrm] at the pre and
        [envGk (kcr - pcost) rrm] to the continuation, [cin c D SZ], JM (W5E) in place of implM.
      B's two layout bounds stay plan_chain_stmtB's (lo + 4384 <= sp; fsstk below sp - 1632).
    v6 port (         ,                 group G10a): plan_postKB follows RtM3DefsPB.plan_postB v6 word for word
    (the frame of UB_rt_entry_plan 6a31c691: 1568 bytes, 196 shadow bytes, the plan at FB + 1072; the dispatch
    registers s3 = shad FB, s7 = SHB, s11 = FB). plan_chain_stmtJKB is unchanged. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.UB_rt_cur AsanUbsan.ZL2W.UB_rt_entry_plan
  AsanUbsan.ZL2W.RtM3DefsPB.
(* RT_iface is Required, not Imported: its entry constants would shadow RtMProg's effects (as in RtM3DefsJK) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section M3PKB.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable fsstk : Z.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
(** the budget-indexed link family *)
Variable glk : Z -> Z -> RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
(** the plan chain's cost bound *)
Variable pcost : Z.
(** the data's chunk, stack- and state-free; declared last *)
Variable cin : Cl -> Z -> Z -> Prop.

Local Notation plan_post := (plan_postB env frame client ffr ffrel ffcells ffheld).
Local Notation fcells := (fcellsB ffcells).
Local Notation JMs := (JM step nexit silent MR RT).
Local Notation envGk k R := (GzCallJB.envGJ RT (glk k R)).

(** plan_postB word for word, with the cursor's input range in [cin] appended *)
(*           (          ): s10 = wz (FB + 448) and s2 = wz (FB + 512) at the dispatch, as
   RtM3DefsPB.plan_postB now states. *)
Definition plan_postKB (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (bs : list byte) (sv : list cell)
    (pl : rt_plan) (rest : list byte) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
         (m : mem) (S1 FB FK P N : Z) (j96 jf jt j0 jg : list byte),
    (ms = MS (mkR (wz lfb_ret_tk) (wz (lfb_sp FK S1)) gp tp t0 t1 t2 sp0 (wz S1) (wz N) a1 a2 a3 a4 a5 a6 a7
                  (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) s8 s9 (wz (FB + 448)) (wz FB) t3 t4 t5 t6)
            Fr (wz lfb_ret_tk) fc None m (seg_rom psegs)
     /\ frm0 fc
     /\ plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest)
     /\ lfb_ctx m lo (bv_unsigned sp0) S1 FB FK (lfb_sp FK S1)
     /\ lo + 4384 <= bv_unsigned sp0 /\ bv_unsigned sp0 < 2 ^ 62
     /\ ((FK = 0 /\ (forall s1 m1, ffrel s1 m1))
         \/ (FK <> 0 /\ ffr c s FB
             /\ (P + N <= FB \/ FB + 1568 <= P) /\ (P + N <= shad FB \/ shad FB + 196 <= P)
             /\ (FB + 1568 <= shad 0 \/ shad UTOP <= FB)))
     /\ rw_cells psegs m (S1 + 24) (m3b_loc FB FK P N j96)
     /\ rw_cells psegs m S1 [CB 24 j0]
     /\ rw_cells psegs m (S1 + 152) [CB (Z.to_nat (bv_unsigned sp0 - 104 - (S1 + 152))) jg]
     /\ rw_cells psegs m (bv_unsigned sp0 - 104) sv
     /\ rw_cells psegs m FB (m3b_hdr ++ [CB 1048 jf])
     /\ plan_cellsPB m (FB + 1072) pl
     /\ rw_cells psegs m (FB + 1504) [CB 64 jt]
     /\ rw_cells psegs m (shad FB) [CB 196 lfb_sh1]
     /\ ro_cells psegs m P (map C1 rest) /\ length rest = Z.to_nat N /\ 0 < P /\ 0 <= N /\ P + N + 8 <= lo
     /\ acc psegs m P N /\ client c s sp0 P N
     /\ env c s m [] sp0 tp lo
     /\ frame c s00 s m00 m sp0 ([sha_of FB 1568; (FB, FB + 1568)] ++ fcells c FK FB)
     /\ zfree m lo (lfb_sp FK S1)
     /\ (FK = 0 \/ ffheld c s m FB))
    /\ cin c P N.

Lemma plan_postKB_B : forall c s00 m00 sp0 gp tp lo bs sv pl rest s ms,
  plan_postKB c s00 m00 sp0 gp tp lo bs sv pl rest s ms -> plan_post c s00 m00 sp0 gp tp lo bs sv pl rest s ms.
Proof.
  intros c s00 m00 sp0 gp tp lo bs sv pl rest s ms
    (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s8 & s9 & t3 & t4 & t5 & t6 & Fr & fc
     & m & S1 & FB & FK & P & N & j96 & jf & jt & j0 & jg & H).
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, s4, s5, s6, s8, s9, t3, t4, t5, t6, Fr, fc, m, S1, FB, FK, P,
    N, j96, jf, jt, j0, jg.
  exact (proj1 H).
Qed.

(** ** the plan chain, budget-indexed: the continuation holds from the dispatch at [kcr - pcost] *)
Definition plan_chain_stmtJKB : Prop :=
  forall (kcr rrm : Z) {A : Type} (k : rt_plan -> list Z -> @M St A) (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo D SZ : Z) (bs : list byte)
    (Σ : RT_iface.rts RT),
  pcost <= kcr ->
  env c s m [] sp tp lo -> envGk kcr rrm Σ c s m [] sp tp lo ->
  frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  0 <= lo -> lo + 4384 <= bv_unsigned sp ->
  0 <= fsstk /\ lo + fsstk <= bv_unsigned sp - 1632 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> client c s sp D SZ -> cin c D SZ -> acc psegs m D SZ ->
  zfree m lo (bv_unsigned sp) ->
  (exists FF0, ffresh c s m FF0 /\ (D + SZ <= FF0 \/ FF0 + rta_ff_size <= D)
               /\ (D + SZ <= shad FF0 \/ shad FF0 + rta_ff_sh <= D)) ->
  (forall s' Σ' ms' pl rest, plan_decode (map (fun b => bv_unsigned b) bs) = (pl, map (fun b => bv_unsigned b) rest) ->
     plan_postKB c s m sp gp tp lo bs (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) pl rest s' ms' ->
     envGk (kcr - pcost) rrm Σ' c s' (ms_mem ms') [] sp tp lo ->
     JMs (k pl (map (fun b => bv_unsigned b) rest)) s' Q Σ' ms') ->
  JMs (let '(pl, rest) := plan_decode (map (fun b => bv_unsigned b) bs) in k pl rest) s Q
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Fr (wz rtb_entry_entry) fc None m (seg_rom psegs)).

End M3PKB.
