(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     m3_inst_stmt = RtTopUStmt.m3u_inst_stmt at the v6 UBSan frame (1008 / 48 / 16; fits - 1072), m3u_post, rtu_entry_entry; the plain twin's 992 / 32 / RtImage entry were wrong for this build. *)
(*         gen_twin_r3: made again from the plain text W5P/P/Fuzz_rt.v (md5                                 ) for the UBSan build; hex and decimal addresses by the cross map with the auipc pairing first. *)
(* rb14-reloc r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(* unit-d            (cli cap r4,                     ): the empty payload's client CL0 is PROVED by RtEnvLXU r3's third rt_client case; no longer a premise. *)
(* cli cap part 3, step 2 (unit-d           ,           s3;                    the instance is ZL2W/RtEnvLXU r2 with
   ZL2/RtMSpec's reff / rzc_spec, St = PState, ptr = gptr): the round trip's fuzz call, [rfuzz_one_g_stmt] at the
   Spec program's fuzz model [RtMSpec.rt_prog_s cu u2win fuel], from ZL2W/RtM3U.m3's conclusion at that instance
   ([m3_inst_stmt], which the instance composition ZL2W/RtM3Inst (          ) gives).
   - the pre: lx_env with no owned blocks IS rt_env at the client mkRtCl LB B canary; the input's bytes are its
     cells (C1); the payload's block is a caller block; the stack budgets come from RT_FUZZ_STACK;
   - the post: m3_post's env / frame at X = [] give lx_post_env with no leaked blocks (lx_pres at X = [] implies it
     at any written list); the caller's block is kept, so payload_ok holds after; the model returns 0 at every leaf
     (rt_fuzz_one ends in ret 0; Lib/ITreeLeaf.implM_reach), so r = 0. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Cells ubsan_halts.Lib.Step.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit_cb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.UR.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU Ubsan.ZL2W.RtEnvLXU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM3U.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop Core.ZL2.RtMProg
  Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.ZhCells.
Local Notation psegs := RtImageU.rtu_psegs.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.

(** ** 1. Small facts *)

Lemma cells_bytes_C1 : forall bs, cells_bytes (map C1 bs) = bs.
Proof. induction bs as [|b bs IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma cells_wf_C1 : forall bs, cells_wf (map C1 bs).
Proof. induction bs as [|b bs IH]; cbn; [exact I| split; [exact I| exact IH]]. Qed.

Lemma ro_cells_C1 : forall m A bs, bytes_at psegs m A bs -> ro_cells psegs m A (map C1 bs).
Proof. intros m A bs H. split; [apply cells_wf_C1| rewrite cells_bytes_C1; exact H]. Qed.

Lemma map_unsigned_to_bytes : forall d, Forall (fun c => 0 <= c < 256) d -> map (fun b => bv_unsigned b) (to_bytes d) = d.
Proof.
  induction d as [|c d IH]; intros H; [reflexivity|]. inversion H as [|c' d' Hc Hd]; subst.
  unfold to_bytes in *. cbn [map]. rewrite (IH Hd). f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

(** the caller's bytes survive a call whose frame keeps the caller's blocks *)
Lemma bytes_at_lx_pres : forall LB SP m m' A bs,
  lx_pres LB SP [] m m' -> bytes_at psegs m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> in_block LB a) ->
  bytes_at psegs m' A bs.
Proof.
  intros LB SP m m' A bs HP (H0 & H1 & HB) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  destruct (HP (A + Z.of_nat i) ltac:(lia) ltac:(split; [cbn; tauto| right; left; apply HR; lia])) as [E _].
  rewrite E. reflexivity.
Qed.

(** every Ok leaf of a tree satisfying [tall P] satisfies P *)
Lemma tleaf_tall : forall {St R} (P : R -> Prop) (t : itree node (exc (R * St))) r s',
  Driver_rt.tall (Driver_rt.okP (St:=St) P) t -> ITreeLeaf.tleaf t (Ok (r, s')) -> P r.
Proof.
  intros St R P t. induction t as [x|n k IH|k IH]; intros r s' HA HL; cbn in HA, HL.
  - subst x. exact HA.
  - destruct HL as [rsp HL]. exact (IH rsp r s' (HA rsp) HL).
  - destruct HL as [bs HL]. exact (IH bs r s' (HA bs) HL).
Qed.

Section Bridge.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (RtMSpec.rzc_spec cu u2win).

(** the Spec program's fuzz call returns 0 at every leaf *)
Lemma rt_fuzz_one_ret0 : forall fuel d, Driver_rt.Mall (fun r => r = 0) (RtMProg.rt_fuzz_one RtMSpec.reff z fuel d).
Proof.
  intros fuel d. unfold RtMProg.rt_fuzz_one. destruct (RtLoop.plan_decode d) as [pl rest].
  cbn [RtMProg.e_bind RtMProg.e_ret RtMSpec.reff].
  apply (Driver_rt.Mall_bind (fun _ => True)); [apply Driver_rt.Mall_true|]. intros _ _.
  apply Driver_rt.Mall_ret. reflexivity.
Qed.

(** ZL2W/RtM3U.m3's conclusion at the instance (St = PState, ptr = gptr, Cl = rt_cl, e = reff, z = rzc_spec cu u2win,
    addr = gaddr, env / frame / client = RtEnvLX's), for the instance's callee stack sizes *)
Definition m3_inst_stmt (cstk : RtM2UDefs.rt_callee -> Z) (hstk : RtM2UMemDefs.rt_hcallee -> Z) (fcstk : Z) : Prop :=
  forall (fuel : nat)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : RtEnvLXU.rt_cl) (s : PState) (lo D SZ : Z) (bs : list byte),
  RtEnvLXU.rt_env c s m [] sp tp lo -> frm0 fc -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp < 2 ^ 62 ->
  (*                     ZL2W/RtTopUStmt.m3u_inst_stmt's body word for word at the v6 UBSan frame (        ):
     the fuzz frame is 1008 bytes with 48 spare below it, the callees' stack 16 lower, the post RtM3U's *)
  0 <= lo -> lo + 48 <= bv_unsigned sp - 1008 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned sp - 1008) ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned sp - 1008) ->
  0 <= fcstk /\ lo + fcstk <= bv_unsigned sp - 1008 ->
  0 < D -> 0 <= SZ -> D + SZ + 8 <= lo ->
  ro_cells psegs m D (map C1 bs) -> length bs = Z.to_nat SZ -> RtEnvLXU.rt_client c s sp D SZ ->
  implM psegs (RtMProg.rt_fuzz_one RtMSpec.reff z fuel (map (fun b => bv_unsigned b) bs)) s
    (RtM3U.m3u_post RtEnvLXU.rt_env RtEnvLXU.rt_frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz SZ) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RtImageU.rtu_entry_entry) fc None m (seg_rom psegs)).

Variables (cstk : RtM2UDefs.rt_callee -> Z) (hstk : RtM2UMemDefs.rt_hcallee -> Z) (fcstk : Z).
Hypothesis M3I : m3_inst_stmt cstk hstk fcstk.
(** the instance's callee stacks fit the fuzz call's budget (RT_FUZZ_STACK = 1 MiB, its frame 1008, 48 spare and the callees 16 lower: 1072) *)
Hypothesis CST : forall k, 0 <= cstk k <= RT_FUZZ_STACK - 1072.
Hypothesis HST : forall h, 0 <= hstk h <= RT_FUZZ_STACK - 1072.
Hypothesis FST : 0 <= fcstk <= RT_FUZZ_STACK - 1072.
(** the empty payload's client: an empty range in the image's static data, RtEnvLXU r3's third rt_client case
    (STATIC_SPLIT =        , GLOBALS_TOP =        ). The driver hands the fuzz call target_run's static buffer
    (       ) for an empty payload. *)
Lemma CL0 : forall c s sp D, (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= D < 0x40000 -> RtEnvLXU.rt_client c s sp D 0.
Proof.
  intros c s sp D HD. unfold RtEnvLXU.rt_client. right; right.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.STATIC_SPLIT,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP. lia.
Qed.

Theorem rfuzz_one_rt : forall fuel, rfuzz_one_g_stmt (RtMSpec.rt_prog_s cu u2win fuel).
Proof.
  intros fuel. unfold rfuzz_one_g_stmt.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    s LB D d lo B errv canary HP LXS ZLS SEW SSP AUX SPB B63 SP62 ST LOC LOG LOSP ERR TP MI SP16 POK DLO DST SOF ADP XC FRM
    E0 E1.
  subst a0 a1.
  pose proof POK as (BYT & RNG & D0 & DB & DL & BLK).
  set (c := RtEnvLXU.mkRtCl LB B canary).
  assert (ENV : RtEnvLXU.rt_env c s m [] sp tp lo).
  { split; [exists errv; unfold lx_env, c; cbn [map app RtEnvLXU.rc_lb RtEnvLXU.rc_b RtEnvLXU.rc_canary]|].
    { split; [exact HP|]. split; [exact LXS|]. split; [exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.ZhCells.zl_statics_U_of_UR _ ZLS)|]. split;
      [exact SEW|]. split; [exact SSP|].
      split; [exact AUX|]. split; [exact SPB|]. split; [exact B63|]. split; [exact ST|]. split; [exact LOC|].
      split; [exact LOG|]. split; [exact ERR|]. split; [exact TP| exact MI]. }
    unfold RT_FUZZ_STACK in LOSP. lia. }
  assert (CLI : RtEnvLXU.rt_client c s sp D (zlength d)).
  { destruct BLK as [-> | (b & Hb & Hlo & Hhi)].
    - exact (CL0 c s sp D (DST eq_refl)).
    - right. left. exists b. split; [exact Hb| split; assumption]. }
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2 ^ 64) in RSP.
  unfold RT_FUZZ_STACK in LOSP.
  pose proof (M3I fuel ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
                lo D (zlength d) (to_bytes d) ENV FRM SP16 SP62
                ltac:(unfold GLOBALS_TOP in LOG; lia) ltac:(lia)
                ltac:(intros k; pose proof (CST k); unfold RT_FUZZ_STACK in *; lia)
                ltac:(intros h; pose proof (HST h); unfold RT_FUZZ_STACK in *; lia)
                ltac:(unfold RT_FUZZ_STACK in FST; lia)
                D0 ltac:(unfold zlength; lia) DLO (ro_cells_C1 m D (to_bytes d) BYT)
                ltac:(unfold to_bytes, zlength; rewrite length_map; lia) CLI) as H3.
  rewrite (map_unsigned_to_bytes d RNG) in H3.
  apply ITreeLeaf.implM_reach in H3.
  unfold RtMSpec.rt_prog_s. unfold LX_FUZZ_RT. fold RtImageU.rtu_entry_entry.
  eapply implM_mono; [exact H3|]. cbv beta. intros r s' ms' (P3 & LEAF).
  assert (R0 : r = 0) by exact (tleaf_tall _ _ r s' (rt_fuzz_one_ret0 fuel d s) LEAF).
  subst r.
  destruct P3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> & FRM' & ENV'
                  & FR').
  destruct ENV' as ([errv' LX'] & _). destruct FR' as (PRES & SO & FA).
  cbn [map RtEnvLXU.rc_lb RtEnvLXU.rc_b RtEnvLXU.rc_canary c] in LX', PRES.
  unfold rfuzz_one_post.
  exists u0, u1, u2, (wz 0), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', [].
  split; [reflexivity|].
  split.
  { split; [exists errv'; exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.ZhCells.lx_env_UR_of_U _ _ _ _ _ _ _ _ _ _
    LX')|].
    split; [exact FRM'|].
    split; [eapply lx_pres_weaken; [exact
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.ZhCells.lx_pres_UR_of_U _ _ _ _ _ PRES)|
      lia| intros b' Hb'; exact Hb'| intros a Ha; cbn in Ha; contradiction]|].
    split; [exact SO| exact FA]. }
  split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|].
  unfold payload_ok. split; [|split; [exact RNG| split; [exact D0| split; [exact DB| split; [exact DL| exact BLK]]]]].
  eapply bytes_at_lx_pres; [exact PRES| exact BYT|].
  intros a Ha. destruct BLK as [-> | (b & Hb & Hlo & Hhi)].
  - cbn in Ha. lia.
  - exists b. unfold to_bytes in Ha. rewrite length_map in Ha. unfold zlength in Hhi. split; [exact Hb| lia].
Qed.
End Bridge.
