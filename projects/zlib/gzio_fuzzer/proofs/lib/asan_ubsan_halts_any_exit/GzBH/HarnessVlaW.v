(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB GzReadContractsB I_alloca GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessWalkS HarnessVlaK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessKitEB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section VlaW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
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
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The poison's premises after the probe stores ([m1]: the stores changed only [P, sp1 - 96), the probes' pages,
    which reach down to [P], at or below the VLA's base), for a cell of [S] bytes, 1 to 65026 (g14a's case 19:
    [n * sz + 1]). *)
Lemma vla_poison_preG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z) (m1 : mem),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> 1 <= S <= 65026 ->
  munch [(P, sp1 - 96)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (sp1 - 96) ->
  lo <= P -> P <= sp1 - 160 - vla_R S ->
  (sp1 - 128 - vla_R S) mod 32 = 0 /\ bv_unsigned (wz (sp1 - 160 - vla_R S)) <= sp1 - 128 - vla_R S - 32
  /\ apois_R (sp1 - 128 - vla_R S) S + 32 <= rt_ceil RT Σ /\ apois_R (sp1 - 128 - vla_R S) S + 32 < 2 ^ 47
  /\ ART RT Σ m1 /\ call_ok RT Σ m1 (wz (sp1 - 160 - vla_R S)) lo.
Proof using AF.
  intros until m1. intros HW HS MU WM MI1 ST96 LP PV.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (RB : 32 <= vla_R S <= 65056 /\ vla_R S mod 32 = 0) by (unfold vla_R; Z.div_mod_to_equations; lia).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  assert (EV : bv_unsigned (wz (sp1 - 160 - vla_R S)) = sp1 - 160 - vla_R S) by (apply unsigned_lit; lia).
  assert (AR1 : apois_R (sp1 - 128 - vla_R S) S = sp1 - 128) .
  { unfold apois_R. unfold vla_R in *. Z.div_mod_to_equations. lia. }
  destruct (stk_split bsegs m1 lo (sp1 - 160 - vla_R S) (sp1 - 96) ST96 ltac:(lia)) as [STV _].
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - unfold vla_R in *. Z.div_mod_to_equations. lia.
  - rewrite EV. lia.
  - rewrite AR1, CE. lia.
  - rewrite AR1. lia.
  - apply (ART_of_munch RT AF Σ m m1 [(P, sp1 - 96)] lo AR); [rewrite SP0; exact LOW | exact MU | exact WM |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia.
  - unfold call_ok. rewrite EV, SP0. unfold RT_STACK, USTACK_TOP.
    split; [exact STV|]. split; [exact LOW|]. split; [lia|]. split; [lia|]. unfold vla_R in *. Z.div_mod_to_equations. lia.
Qed.

(** The probe store's page as one writable stack range (cases 3 and 8: one probe at sp1 - 4192). *)
Lemma probe1_stk : forall (m1 : mem) lo sp1 (jp : list byte), lo <= sp1 - 4192 ->
  stk bsegs m1 lo (sp1 - 4192) -> rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] -> stk bsegs m1 lo (sp1 - 96).
Proof.
  intros m1 lo sp1 jp LP ST1 FR1. pose proof (stk_of_rw_cells bsegs m1 _ _ FR1) as SF. cbn [cells_size csize Nat.add] in SF.
  replace (sp1 - 4192 + Z.of_nat 4096) with (sp1 - 96) in SF by lia.
  exact (stk_merge bsegs m1 _ (sp1 - 4192) _ ST1 SF ltac:(lia)).
Qed.

(** The poison's premises at the probe's memory [m1], for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_poison_pre : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S : Z) (m1 : mem)
    (jp : list byte),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest -> 1 <= S <= 256 ->
  munch [(sp1 - 4192, sp1 - 96)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (sp1 - 4192) ->
  rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] ->
  (sp1 - 128 - vla_R S) mod 32 = 0 /\ bv_unsigned (wz (sp1 - 160 - vla_R S)) <= sp1 - 128 - vla_R S - 32
  /\ apois_R (sp1 - 128 - vla_R S) S + 32 <= rt_ceil RT Σ /\ apois_R (sp1 - 128 - vla_R S) S + 32 < 2 ^ 47
  /\ ART RT Σ m1 /\ call_ok RT Σ m1 (wz (sp1 - 160 - vla_R S)) lo.
Proof using AF.
  intros until jp. intros HW HS MU WM MI1 ST1 FR1.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  assert (RB : 32 <= vla_R S <= 256) by (unfold vla_R; Z.div_mod_to_equations; lia).
  exact (vla_poison_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S (sp1 - 4192) m1 HW
           ltac:(lia) MU WM MI1 (probe1_stk m1 lo sp1 jp ltac:(lia) ST1 FR1) ltac:(lia) ltac:(lia)).
Qed.

Lemma stk_eq3 : forall (m : mem) lo hi hi', stk bsegs m lo hi -> hi = hi' -> stk bsegs m lo hi'.
Proof. intros m lo hi hi' H E. subst hi'. exact H. Qed.

Lemma stk_eq3b : forall (m : mem) lo lo' hi hi', stk bsegs m lo hi -> lo = lo' -> hi = hi' -> stk bsegs m lo' hi'.
Proof. intros m lo lo' hi hi' H E1 E2. subst lo' hi'. exact H. Qed.

Lemma size_map_C8_3 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.

(** The harness's cells lie in the stack from the mode cell's VLA [sp1 - 96] to the entry's sp. *)
Lemma hcells_stk3 : forall (m : mem) (usp sp1 f file : Z) (live8 : bool) (rsav : list word),
  hcellsP m usp sp1 f file live8 rsav -> sp1 + 136 <= usp - 104 -> stk bsegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f file live8 rsav HC SU.
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & _) & (vb & HV & _) & (jb & H2) & H3 & H4 & _ & _ & _ & (jv & H8) & _).
  pose proof (stk_of_rw_cells bsegs m _ _ H8) as K0.
  pose proof (stk_of_rw_cells bsegs m _ _ H1) as K1.
  pose proof (stk_of_rw_cells bsegs m _ _ HV) as KV.
  pose proof (stk_of_rw_cells bsegs m _ _ H2) as K2.
  pose proof (stk_of_rw_cells bsegs m _ _ H3) as K3.
  rewrite size_map_C8_3, H4 in K3.
  cbn [cells_size csize Nat.add] in K0, K1, KV, K2.
  rewrite ?Nat.add_0_r, ?Z2Nat.id in K2 by lia.
  assert (E0 : stk bsegs m (sp1 - 96) sp1) by (eapply stk_eq3; [exact K0 | lia]).
  assert (E1 : stk bsegs m sp1 (sp1 + 128)) by (eapply stk_eq3; [exact K1 | lia]).
  assert (EV : stk bsegs m (sp1 + 128) (sp1 + 136)) by (eapply stk_eq3; [exact KV | lia]).
  assert (E2 : stk bsegs m (sp1 + 136) (usp - 104)) by (eapply stk_eq3; [exact K2 | lia]).
  assert (E3 : stk bsegs m (usp - 104) usp) by (eapply stk_eq3; [exact K3 | lia]).
  apply (stk_merge bsegs m _ sp1 _ E0); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 128) _ E1); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 136) _ EV); [| lia].
  exact (stk_merge bsegs m _ (usp - 104) _ E2 E3 ltac:(lia)).
Qed.

(** The world at the callee's entry, from the world at the case, the probe stores ([m1]: only [P, sp1 - 96) changed,
    still writable stack), the poison ([Σ1], [m2]) and the store of the VLA's base [V] in the last-VLA cell ([m3]):
    env at the VLA's sp, the frame across, the handle, the harness's cells with the new base, the VLA's bytes, the
    runtime, and every byte of client memory kept but the probes' and the cell's. *)
Lemma vla_world_preG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z)
    (m1 m2 m3 : mem) (Σ1 : rts RT),
  1 <= S <= 65026 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(P, sp1 - 96)] m m1 -> wmono bsegs m m1 ->
  stk bsegs m1 P (sp1 - 96) -> lo <= P -> P <= sp1 - 160 - vla_R S ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  envA Σ1 (cl_push c (f, 2%nat)) s m3 (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3 (wz usp) []
  /\ gzf s m3 file r
  /\ hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3 /\ stk bsegs m3 lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x)
  /\ wmono bsegs m m3.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3.
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R S) as V eqn:EV.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EVu in RAF2, RP2.
  destruct RAF2 as (AR2 & MI2 & WM2 & ST2).
  (* every byte of client memory at Σ and V, but the probes' and the cell's, is kept *)
  assert (AG : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) V (bv_unsigned x) ->
                 ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) ->
                 m3 x = m x).
  { intros x Hc Hp Hs. rewrite (MU3 x) by (cbn [outside]; split; [exact Hs | exact I]).
    rewrite (RP2 x Hc). apply MU1. cbn [outside]. split; [exact Hp | exact I]. }
  assert (WM03 : wmono bsegs m m3) by exact (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _ WM1 WM2) WM3).
  (* the fake frame, its shadow and musl's errno lie below lo *)
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHL : shad f + 32 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (AGF : forall x : word, f <= bv_unsigned x < f + 248 -> m3 x = m x).
  { intros x Hx. apply AG; [| lia | lia]. right; right; right; left. exists f, 2%nat.
    split; [exact INF | rewrite fs_size_2; lia]. }
  assert (AGS : forall x : word, shad f <= bv_unsigned x < shad f + 32 -> m3 x = m x).
  { intros x Hx. apply AG; [| lia | lia]. right; right; right; right. exists f, 2%nat.
    split; [exact INF | rewrite fs_size_2, FS1; lia]. }
  assert (AGE : forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m3 x = m x).
  { intros x Hx. apply AG; [| unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia | unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia].
    right; left. apply client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (AGT : forall x : word, sp1 - 96 <= bv_unsigned x < sp1 + 128 \/ sp1 + 136 <= bv_unsigned x < 2 ^ 47 ->
                  m3 x = m x).
  { intros x Hx. apply AG; [left; unfold USTACK_TOP; lia | lia | lia]. }
  (* the harness's cells, the last-VLA cell now V *)
  assert (HC3 : hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav).
  { destruct HC as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9w) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8))))) (conj (ex_intro _ V (conj CELL3 _)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    - apply (rw_cells_agree_nw bsegs m m3 sp1 _ H1). intros x Hx. apply AGT. cbn [cells_size csize Nat.add] in Hx. lia.
    - unfold vb_okP, FUZZ_STACK_GZ. split; [subst V; unfold vla_R in *; Z.div_mod_to_equations; lia | lia].
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 + 136) _ H2). intros x Hx. apply AGT.
      cbn [cells_size csize Nat.add] in Hx. rewrite ?Nat.add_0_r, ?Z2Nat.id in Hx by lia. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (usp - 104) _ H3). intros x Hx. apply AGT.
      rewrite size_map_C8_3, H4 in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 f _ H5). intros x Hx. apply AGF. unfold hw_hd in Hx.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (f + 32) _ H6). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia.
    - rewrite FS in H7 |- *. apply (rw_cells_agree_nw bsegs m m3 (shad f) _ H7). intros x Hx. apply AGS. unfold hw_sh in Hx.
      cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (sp1 - 96) _ H8). intros x Hx. apply AGT. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 (f + 64) _ H9w). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia. - apply (rw_cells_agree_nw bsegs m m3 (f + 128) _ H9). intros x Hx. apply AGF. cbn [cells_size csize Nat.add] in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m3 D_defs.ERRNO_A _ H10). intros x Hx. apply AGE.
      cbn [cells_size csize Nat.add] in Hx. lia. }
  (* the VLA's bytes: from the probes' stack, kept by the poison (stack above V) and the cell's store *)
  assert (VLA3 : exists jv, rw_cells bsegs m3 V [CB (Z.to_nat (vla_R S + 64)) jv]).
  { destruct (stk_split bsegs m1 P V (sp1 - 96) STP ltac:(lia)) as [_ SVV].
    destruct (stk_carve bsegs m1 V (sp1 - 96) (Z.to_nat (vla_R S + 64)) SVV ltac:(lia)) as [_ (jv & FV)].
    replace (sp1 - 96 - Z.of_nat (Z.to_nat (vla_R S + 64))) with V in FV by lia.
    exists jv. apply (rw_cells_agree_nw bsegs m1 m3 V _ FV). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    rewrite (MU3 x) by (cbn [outside]; split; [lia | exact I]). apply RP2. left. unfold USTACK_TOP. lia. }
  (* the stack below V (the poison's own frame) and the runtime after the cell's store *)
  assert (STK3 : stk bsegs m3 lo V).
  { apply (stk_transport_disjoint bsegs _ m2 m3 lo V ST2 MU3 WM3). cbn [disjoint_from]. split; [lia | exact I]. }
  assert (AR3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m2 m3 [(sp1 + 128, sp1 + 136)] lo AR2); [rewrite SP1, SP0; exact LOW | exact MU3 | exact WM3 |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (AP : apois_R (sp1 - 128 - vla_R S) S = sp1 - 128) by (unfold apois_R; Z.div_mod_to_equations; lia).
  assert (CE1 : rt_ceil RT Σ1 = V).
  { rewrite (apois_ceil RT Σ Σ1 (sp1 - 128 - vla_R S) S VS1); [lia | Z.div_mod_to_equations; lia | lia | rewrite AP, CE; lia
      | rewrite CE; Z.div_mod_to_equations; lia]. }
  (* env and the frame at c, at the entry's sp: law_A_keep across all three changes *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 2%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk bsegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f file _ rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (STKu3 : stk bsegs m3 lo usp).
  { destruct VLA3 as (jv & VL). pose proof (stk_of_rw_cells bsegs m3 _ _ VL) as SV. cbn [cells_size csize Nat.add] in SV.
    rewrite Nat.add_0_r, Z2Nat.id in SV by lia.
    apply (stk_merge bsegs m3 _ V _ STK3); [| lia].
    apply (stk_merge bsegs m3 _ (sp1 - 96) _); [eapply stk_eq3; [exact SV | lia] | exact (hcells_stk3 m3 usp sp1 f file _ rsav HC3 ltac:(lia)) | lia]. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned r)) (bv_unsigned a) -> m3 a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG; [apply (aclient_sp_le _ _ usp V); [exact H1 | lia] | lia | lia]). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3 (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM03 MI3
              ltac:(rewrite EUU; exact STKu3)) as [ENu3 FRu3].
  (* env at the VLA's sp, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV3 : env c s m3 (owned r) (wz V) tp lo).
  { apply (L_push c s m3 m3 (owned r) (wz usp) (wz V) tp lo ENu3); [rewrite EVu, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MI3]. }
  assert (INF1 : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; exact INF).
  pose proof (af_frames_range RT AF Σ1 m3 f 2%nat AR3 INF1) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (OWN1 : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned r)) by (rewrite LV1; exact OWN).
  assert (ENp3 : env (cl_push c (f, 2%nat)) s m3 (owned r) (wz V) tp lo).
  { apply (P3 c (f, 2%nat) s m3 (owned r) (wz V) tp lo ENV3); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN1]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF3 : gzf s m3 file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m3 file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM03].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, n) Hpn). }
    pose proof (af_live_range RT AF Σ m (addr p) n AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG; [| lia | lia]. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  refine (conj (conj ENp3 (conj TP (conj OWN1 (conj _ (conj _ _))))) (conj FRu3 (conj GZF3 (conj HC3 (conj VLA3
            (conj AR3 (conj STK3 (conj CE1 (conj AG WM03))))))))).
  - rewrite LV1. exact ICL.
  - rewrite FRS1. exact IFR.
  - rewrite LV1. exact LENO.
Qed.

(** [vla_world_preG]'s world after the VLA's data is filled (cases 1, 2, 11/3-4: patch 03's memset, the memcpy of
    the input, the NUL): from [m3] to [m3f] only the data [A, A + S) of the client's memory at V changes, and the
    runtime's state [Σ1] and its stack facts hold at [m3f]. *)
Lemma vla_world_preF : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S P : Z)
    (m1 m2 m3 m3f : mem) (Σ1 : rts RT),
  1 <= S <= 65026 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(P, sp1 - 96)] m m1 -> wmono bsegs m m1 ->
  stk bsegs m1 P (sp1 - 96) -> lo <= P -> P <= sp1 - 160 - vla_R S ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  (* the fill *)
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 128 - vla_R S <= bv_unsigned x < sp1 - 128 - vla_R S + S) -> m3f x = m3 x) ->
  wmono bsegs m3 m3f -> mem_inv bsegs m3f -> ART RT Σ1 m3f -> stk bsegs m3f lo (sp1 - 160 - vla_R S) ->
  stk bsegs m3f (sp1 - 160 - vla_R S) (sp1 - 96) ->
  envA Σ1 (cl_push c (f, 2%nat)) s m3f (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3f (wz usp) []
  /\ gzf s m3f file r
  /\ hcellsP m3f usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ (exists jv, rw_cells bsegs m3f (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3f /\ stk bsegs m3f lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3f x = m x)
  /\ wmono bsegs m m3f.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3 FL WMf MIf ARf STf SVf.
  destruct (vla_world_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S P m1 m2 m3 Σ1 HS HW MU1
              WM1 STP LP PV VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (_ & _ & _ & HC3 & _ & _ & _ & CE1 & AG3 & WM03).
  pose proof HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & SZ0).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  remember (sp1 - 160 - vla_R S) as V eqn:EV.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* every byte of client memory at Σ and V, but the probes', the data's and the cell's, is kept *)
  assert (AG : forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) V (bv_unsigned x) ->
                 ~ (P <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) ->
                 m3f x = m x).
  { intros x Hc Hp Hs. rewrite (FL x Hc) by lia. exact (AG3 x Hc Hp Hs). }
  assert (WM03f : wmono bsegs m m3f) by exact (wmono_trans bsegs _ _ _ WM03 WMf).
  (* the harness's cells: client memory at V, apart from the data *)
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHL : shad f + 32 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (FK : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 \/ f <= bv_unsigned x < f + 248
                 \/ shad f <= bv_unsigned x < shad f + 32
                 \/ D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m3f x = m3 x).
  { intros x Hx. apply FL; [| unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia].
    destruct Hx as [Hx | [Hx | [Hx | Hx]]].
    - left. unfold USTACK_TOP. lia.
    - right; right; right; left. exists f, 2%nat. split; [exact INF | rewrite fs_size_2; lia].
    - right; right; right; right. exists f, 2%nat. split; [exact INF | rewrite fs_size_2, FS1; lia].
    - right; left. apply client_static_intro. unfold D_defs.ERRNO_A, D_defs.TP_A in *. lia. }
  assert (CELLf : rw_cells bsegs m3f (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3 m3f _ _ CELL3). intros x Hx. apply FK. left.
    cbn [cells_size csize Nat.add] in Hx. lia. }
  assert (HCf : hcellsP m3f usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav).
  { destruct HC3 as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9w) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8))))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    all: first [ apply (rw_cells_agree_nw bsegs m3 m3f _ _ H1) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ HV)
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H2) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H3)
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H5) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw bsegs m3 m3f _ _ H7))
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H8) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H9w) | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H9)
               | apply (rw_cells_agree_nw bsegs m3 m3f _ _ H10) ].
    all: intros x Hx; apply FK; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia; lia. }
  (* the VLA's bytes and the stack *)
  assert (VLAf : exists jv, rw_cells bsegs m3f V [CB (Z.to_nat (vla_R S + 64)) jv]).
  { destruct (stk_carve bsegs m3f V (sp1 - 96) (Z.to_nat (vla_R S + 64)) SVf ltac:(lia)) as [_ (jv & FV)].
    replace (sp1 - 96 - Z.of_nat (Z.to_nat (vla_R S + 64))) with V in FV by lia.
    exists jv. exact FV. }
  (* env and the frame at c, at the entry's sp: law_A_keep across all the changes *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 2%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk bsegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f file _ rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (STKu3 : stk bsegs m3f lo usp).
  { apply (stk_merge bsegs m3f _ V _ STf); [| lia].
    apply (stk_merge bsegs m3f _ (sp1 - 96) _ SVf); [exact (hcells_stk3 m3f usp sp1 f file _ rsav HCf ltac:(lia)) | lia]. }
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned a) ->
             outside (fp_of addr (owned r)) (bv_unsigned a) -> m3f a = m a).
  { intros a H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned a) A0 LOW (fun e H => H) (fun e H => H) H0) as [Ha|Ha];
      (apply AG; [apply (aclient_sp_le _ _ usp V); [exact H1 | lia] | lia | lia]). }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m3f (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM03f MIf
              ltac:(rewrite EUU; exact STKu3)) as [ENu3 FRu3].
  (* env at the VLA's sp, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV3 : env c s m3f (owned r) (wz V) tp lo).
  { apply (L_push c s m3f m3f (owned r) (wz usp) (wz V) tp lo ENu3); [rewrite EVu, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MIf]. }
  assert (INF1 : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; exact INF).
  pose proof (af_frames_range RT AF Σ1 m3f f 2%nat ARf INF1) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (OWN1 : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned r)) by (rewrite LV1; exact OWN).
  assert (ENp3 : env (cl_push c (f, 2%nat)) s m3f (owned r) (wz V) tp lo).
  { apply (P3 c (f, 2%nat) s m3f (owned r) (wz V) tp lo ENV3); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN1]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF3 : gzf s m3f file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m3f file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM03f].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p n] & Epn & Hpn). cbn [fst snd] in Epn.
    injection Epn as <- <-.
    assert (INL : In (addr p, n) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, n) Hpn). }
    pose proof (af_live_range RT AF Σ m (addr p) n AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG; [| lia | lia]. right; right; left. exists (addr p), n. split; [exact INL | lia]. }
  refine (conj (conj ENp3 (conj TP (conj OWN1 (conj _ (conj _ _))))) (conj FRu3 (conj GZF3 (conj HCf (conj VLAf
            (conj ARf (conj STf (conj CE1 (conj AG WM03f))))))))).
  - rewrite LV1. exact ICL.
  - rewrite FRS1. exact IFR.
  - rewrite LV1. exact LENO.
Qed.

(** [vla_world_preG] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_pre : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest (S : Z)
    (m1 m2 m3 : mem) (jp : list byte) (Σ1 : rts RT),
  1 <= S <= 256 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(sp1 - 4192, sp1 - 96)] m m1 -> wmono bsegs m m1 ->
  rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp] ->
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R S) S (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_after RT Σ1 (bv_unsigned (wz (sp1 - 160 - vla_R S))) lo m1 m2 ->
  rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz (sp1 - 160 - vla_R S))) m1 m2 ->
  munch [(sp1 + 128, sp1 + 136)] m2 m3 -> wmono bsegs m2 m3 -> mem_inv bsegs m3 ->
  rw_cells bsegs m3 (sp1 + 128) [C8 (wz (sp1 - 160 - vla_R S))] ->
  envA Σ1 (cl_push c (f, 2%nat)) s m3 (owned r) (wz (sp1 - 160 - vla_R S)) tp lo
  /\ frame c s s m m3 (wz usp) []
  /\ gzf s m3 file r
  /\ hcellsP m3 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav
  /\ (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv])
  /\ ART RT Σ1 m3 /\ stk bsegs m3 lo (sp1 - 160 - vla_R S)
  /\ rt_ceil RT Σ1 = sp1 - 160 - vla_R S
  /\ (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x)
  /\ wmono bsegs m m3.
Proof using AF LAWS CLAWS PUSH LAWK ZRDK ZRIK.
  intros until Σ1. intros HS HW MU1 WM1 FR1 VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  assert (RB : 32 <= vla_R S <= 256) by (unfold vla_R; Z.div_mod_to_equations; lia).
  pose proof (stk_of_rw_cells bsegs m1 _ _ FR1) as SF. cbn [cells_size csize Nat.add] in SF.
  replace (sp1 - 4192 + Z.of_nat 4096) with (sp1 - 96) in SF by lia.
  exact (vla_world_preG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest S (sp1 - 4192) m1 m2 m3 Σ1
           ltac:(lia) HW MU1 WM1 SF ltac:(lia) ltac:(lia) VS1 LV1 FRS1 SP1 RAF2 RP2 MU3 WM3 MI3 CELL3).
Qed.

(** The world at the join after the case: from the world at the case, [vla_world_pre]'s facts at the callee's entry
    ([m3], [Σ1]), the callee's post ([m4], [Σ2]; its footprint the [sz] bytes at the VLA's data [A]) and the unpoison's
    ([m5], [Σ3]).  The call and the unpoison keep the harness's cells (above the VLA's sp, the fake frame, errno),
    the input (a client chunk) and the stack above the VLA; the unpoison gives the runtime's stack shadow back. *)
Lemma vla_world_postG : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65026 -> 0 <= sz <= vS -> lo <= P -> 0 < zlen (pin ++ rest) ->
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
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    [(sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz)] ->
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
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP ZPR HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 RAF4 FRS2 CR2 SP2 VS2 LV2
    GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  (* hcellsP's flag for the cell at sp1 + 8: true before (the input holds the operation's bytes) and after (one more
     operation done) *)
  assert (EF0 : (0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i) = true)
    by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR).
  assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (S i)) = true)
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
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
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
  (* the callee's frame at the harness's sp: its footprint lies below sp1 - 96 *)
  assert (FRM4h : frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 96)) [(A, A + sz)]).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  assert (OX : forall x, sp1 - 96 <= x \/ x < A -> outside [(A, A + sz)] x).
  { intros x Hx. cbn [outside]. split; [lia | exact I]. }
  (* the harness's cells across the callee (hcells_afterA) and across the unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f file true rsav).
  { apply (hcells_afterA m3 m4 usp sp1 f file true rsav HC3); [| | | | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_2; lia | apply OX; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_2; lia | apply OX; unfold shad, SHB in Hx; Z.div_mod_to_equations; lia].
    - intros x Hx. exact (L_ckeep _ s s' m3 m4 (wz V) _ D_defs.ERRNO_A 4 x FRM4 (ERRC _ s _) Hx
                            (OX (bv_unsigned x) ltac:(unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia))). }
  assert (AG5 : forall x : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) V (bv_unsigned x) -> m5 x = m4 x)
    by exact RP5.
  assert (HC5 : hcellsP m5 usp sp1 f file true rsav).
  { destruct HC4 as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (jw & H9w) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8))))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
              (ex_intro _ ve _)))))))))))).
    all: first [ apply (rw_cells_agree_nw bsegs m4 m5 _ _ H1) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ HV)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H2) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H3)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H5) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw bsegs m4 m5 _ _ H7))
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H8) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9w) | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H9)
               | apply (rw_cells_agree_nw bsegs m4 m5 _ _ H10) ].
    all: intros x Hx; apply AG5; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia.
    all: first [ left; unfold USTACK_TOP; lia
               | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; lia]
               | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia ]. }
  assert (OX2 : forall x, x < A \/ A + sz <= x -> outside [(A, A + sz)] x).
  { intros x Hx. cbn [outside]. split; [lia | exact I]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk bsegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; lia)) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; lia).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OX2; lia]. }
    pose proof (rw_cells_agree_nw bsegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw bsegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr bsegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw bsegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; lia)) as RB5.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells bsegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge bsegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge bsegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); lia | lia]. }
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
  (* the frame since the entry: the changes before the callee, the callee (its buffer was no client memory at the
     entry), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (FDROP c s s' m3 m4 (wz usp) [(A, A + sz)] ERRNO_IV Σ0 s0st m00 [] (wz usp) tp lo
             (L_mono c s s' m3 m4 (wz usp) (wz V) _ _ (P5 c (f, 2%nat) s s' m3 m4 (wz V) _ FRM4)
                ltac:(rewrite EUU, EVu; lia) (fun x H => H)) E0).
    intros iv x Hin Hx _. destruct Hin as [<- | []]. cbn [fst snd] in Hx. split; [unfold USTACK_TOP; lia |].
    rewrite EUU. intros Hc.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo x A0 LOW (fun e H => H) (fun e H => H) Hc); lia. }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 2%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; lia | intros x _; exact I]. }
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
    rewrite AG5 by (right; right; left; exists p, n; split; [exact INL2 | lia]).
    rewrite (L_ckeep _ s s' m3 m4 (wz (sp1 - 96)) _ (dp + zlen pin) (zlen rest) x FRM4h CLs) by
      (first [lia | apply OX2; lia]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | lia] | lia | lia]. }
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
  assert (HC5' : hcellsP m5 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav)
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
  - exact (stk_merge bsegs m5 _ V _ ST5 ST55 ltac:(lia)).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

(** [vla_world_postG] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_post : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 256 -> 0 <= sz <= vS -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_pre's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    [(sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz)] ->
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
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ ZPR HW. pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                          & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  exact (vla_world_postG i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest vS sz (sp1 - 4192) m3 Σ1
           s' m4 Σ2 r' m5 Σ3 fn HI ltac:(lia) HSZ ltac:(lia) ZPR HW).
Qed.

(** [vla_world_postG] for a callee whose footprint is the [sz] bytes at the VLA's data and musl's errno
    ([ERRNO_IV]), and whose post gives errno's cell back: zlib 1.4's read side.  The harness's cells across the callee by HarnessKitEB's [hcells_afterEA] (errno's cell
    from the callee's post); the frame since the entry drops the buffer by [FDROP] and keeps errno. *)
Lemma vla_world_postGE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz P : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 65026 -> 0 <= sz <= vS -> lo <= P -> 0 < zlen (pin ++ rest) ->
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
  (* the callee's post: its footprint the buffer and errno, errno's cell back *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    ((sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz) :: ERRNO_IV) ->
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
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ LP ZPR HW VS1 LV1 FRS1 SP1 CR1 FR3 HC3 VLA3 CE1 AG EN4 FRM4 HE4 RAF4 FRS2 CR2 SP2 VS2
    LV2 GZF4 MOK4 API4 SZ4 ARR4 VS3 LV3 FRS3 SP3 CR3 RAF5 RP5.
  (* hcellsP's flag for the cell at sp1 + 8: true before (the input holds the operation's bytes) and after (one more
     operation done) *)
  assert (EF0 : (0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i) = true)
    by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR).
  assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (S i)) = true)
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
  assert (CE : rt_ceil RT Σ = sp1 - 96) by (apply (hw_ceil RT Σ0 Σ sp1 vsh VSH LVS ltac:(lia)); Z.div_mod_to_equations; lia).
  (* errno lies in the image's statics: apart from the fake frame and the live chunks *)
  pose proof errno_below as EB0. pose proof errno_above as EA0.
  pose proof (af_frames_range RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & FRGr & _).
  rewrite fs_size_2 in FRGr.
  remember (sp1 - 160 - vla_R vS) as V eqn:EV.
  remember (sp1 - 128 - vla_R vS) as A eqn:EA.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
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
  assert (EVe : D_defs.ERRNO_A + 4 <= V) by (unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia).
  (* an address is outside the callee's footprint when it is outside the buffer and outside errno's cell *)
  assert (OXE : forall x, x < A \/ A + sz <= x -> x < D_defs.ERRNO_A \/ D_defs.ERRNO_A + 4 <= x ->
                  outside ((A, A + sz) :: ERRNO_IV) x).
  { intros x Hb He. cbn [outside]. split; [lia | exact (errno_out x He)]. }
  (* the callee's frame at the harness's sp: its footprint lies below sp1 - 96 *)
  assert (FRM4h : frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 96)) ((A, A + sz) :: ERRNO_IV)).
  { apply (L_mono _ s s' m3 m4 (wz (sp1 - 96)) (wz V) _ _ FRM4); [rewrite EUS, EVu; lia | intros x H; exact H]. }
  (* the harness's cells across the callee (hcells_afterEA: errno's cell from the callee's post) and across the
     unpoison (client memory at Σ2 and V) *)
  assert (HC4 : hcellsP m4 usp sp1 f file true rsav).
  { apply (hcells_afterEA m3 m4 usp sp1 f file true rsav HC3); [| | | exact HE4 | lia | lia].
    - intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OXE; lia].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [left; rewrite fs_size_2; lia | apply OXE; first [lia | unfold SEGTOP_A in *; lia]].
    - intros x Hx. apply (P8 _ s s' m3 m4 (wz V) _ f 2%nat x FRM4 INFc ltac:(lia));
        [right; rewrite fs_size_2; lia
        | apply OXE; [unfold shad, SHB in Hx; Z.div_mod_to_equations; lia
                     | right; unfold shad, SHB in Hx; unfold D_defs.ERRNO_A, D_defs.TP_A in *;
                       Z.div_mod_to_equations; lia]]. }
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
    all: first [ left; unfold USTACK_TOP; lia
               | right; right; right; left; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2; lia]
               | right; right; right; right; exists f, 2%nat; split; [exact INF2 | rewrite fs_size_2, FS1; lia]
               | right; left; apply client_static_intro; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia ]. }
  (* the VLA's stack, back from the callee (its buffer an array again) and the unpoison *)
  assert (ST55 : stk bsegs m5 V (sp1 - 96)).
  { destruct VLA3 as (jv & VL).
    pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                  [32%nat; Z.to_nat sz; Z.to_nat (vla_R vS + 32 - sz)] VL ltac:(cbn [sum_nat]; lia)) as VS.
    cbn [app mk_CB_cells] in VS.
    lazymatch type of VS with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
      pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS) as [Va Vbc];
      pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [_ Vc] end.
    cbn [cells_size csize Nat.add] in Vc.
    assert (AG35 : forall x : word, V <= bv_unsigned x < A \/ A + sz <= bv_unsigned x < sp1 - 96 -> m5 x = m3 x).
    { intros x Hx. rewrite AG5 by (left; unfold USTACK_TOP; lia).
      apply (L_above _ s s' m3 m4 (wz V) _ x FRM4); [rewrite EVu; lia | apply OXE; lia]. }
    pose proof (rw_cells_agree_nw bsegs m3 m5 V _ Va ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Va5.
    pose proof (rw_cells_agree_nw bsegs m3 m5 _ _ Vc ltac:(intros x Hx; apply AG35; cbn [cells_size csize Nat.add] in Hx;
                                                         lia)) as Vc5.
    destruct ARR4 as (bs & LB & UB).
    pose proof (rw_cells_of_u8arr bsegs m4 A bs UB) as RB4.
    pose proof (rw_cells_agree_nw bsegs m4 m5 A _ RB4 ltac:(intros x Hx; apply AG5; left;
                  cbn [cells_size csize Nat.add] in Hx; unfold USTACK_TOP; lia)) as RB5.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Va5) as K1. pose proof (stk_of_rw_cells bsegs m5 _ _ RB5) as K2.
    pose proof (stk_of_rw_cells bsegs m5 _ _ Vc5) as K3. cbn [cells_size csize Nat.add] in K1, K2, K3.
    apply (stk_merge bsegs m5 _ A _); [eapply stk_eq3; [exact K1 | lia] | | lia].
    apply (stk_merge bsegs m5 _ (A + sz) _); [eapply stk_eq3; [exact K2 | lia] | apply (stk_eq3b m5 _ _ _ _ K3); lia | lia]. }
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
  (* the frame since the entry: the changes before the callee, the callee (its buffer was no client memory at the
     entry: dropped by FDROP; errno stays), the unpoison *)
  assert (FR3e : frame c s s m m3 (wz usp) ERRNO_IV)
    by (apply (L_mono c s s m m3 (wz usp) (wz usp) [] ERRNO_IV FR3); [lia | intros x _; exact I]).
  assert (FRG : frame c s s' m3 m4 (wz usp) ERRNO_IV).
  { apply (FDROP c s s' m3 m4 (wz usp) ((A, A + sz) :: ERRNO_IV) ERRNO_IV Σ0 s0st m00 [] (wz usp) tp lo
             (L_mono c s s' m3 m4 (wz usp) (wz V) _ _ (P5 c (f, 2%nat) s s' m3 m4 (wz V) _ FRM4)
                ltac:(rewrite EUU, EVu; lia) (fun x H => H)) E0).
    intros iv x Hin Hx HO. destruct Hin as [<- | Hin].
    - cbn [fst snd] in Hx. split; [unfold USTACK_TOP; lia |].
      rewrite EUU. intros Hc.
      destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo x A0 LOW (fun e H => H) (fun e H => H) Hc); lia.
    - (* an address of errno's cell is not outside ERRNO_IV *)
      exfalso. unfold ERRNO_IV in Hin, HO. destruct Hin as [<- | []].
      cbn [fst snd] in Hx. cbn [outside] in HO. destruct HO as [HO _]. lia. }
  assert (FRU : frame c s' s' m4 m5 (wz usp) ERRNO_IV).
  { apply (L_mono c s' s' m4 m5 (wz usp) (wz V) [] ERRNO_IV (P5 c (f, 2%nat) s' s' m4 m5 (wz V) [] FRU5));
      [rewrite EUU, EVu; lia | intros x _; exact I]. }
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
      (first [lia | apply OXE; first [lia | unfold SEGTOP_A in *; lia]]).
    apply AG; [right; right; left; exists p, n; split; [exact INL | lia] | lia | lia]. }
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
  assert (HC5' : hcellsP m5 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav)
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
  - exact (stk_merge bsegs m5 _ V _ ST5 ST55 ltac:(lia)).
  - rewrite FRS3, FRS2, FRS1, FRS. reflexivity.
  - rewrite SP3, SP2, SP1, SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. rewrite LV3. rewrite LV1 in LV2. lia.
Qed.

(** [vla_world_postGE] for one probe at sp1 - 4192 (cases 3 and 8). *)
Lemma vla_world_postE : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest (vS sz : Z)
    (m3 : mem) (Σ1 : rts RT) (s' : St) (m4 : mem) (Σ2 : rts RT) (r' : option G) (m5 : mem) (Σ3 : rts RT)
    (fn : gz_fn),
  (i <= 1)%nat -> 1 <= vS <= 256 -> 0 <= sz <= vS -> 0 < zlen (pin ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  (* vla_world_pre's facts *)
  rt_vsh RT Σ1 = apois_vsh (sp1 - 128 - vla_R vS) vS (rt_ceil RT Σ) ++ rt_vsh RT Σ ->
  rt_live RT Σ1 = rt_live RT Σ -> rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_credit RT Σ1 = rt_credit RT Σ ->
  frame c s s m m3 (wz usp) [] -> hcellsP m3 usp sp1 f file ((0 <? zlen (pin ++ rest)) || (0 <? Z.of_nat i)) rsav ->
  (exists jv, rw_cells bsegs m3 (sp1 - 160 - vla_R vS) [CB (Z.to_nat (vla_R vS + 64)) jv]) ->
  rt_ceil RT Σ1 = sp1 - 160 - vla_R vS ->
  (forall x : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (sp1 - 160 - vla_R vS) (bv_unsigned x) ->
        ~ (sp1 - 4192 <= bv_unsigned x < sp1 - 96) -> ~ (sp1 + 128 <= bv_unsigned x < sp1 + 136) -> m3 x = m x) ->
  (* the callee's post: its footprint the buffer and errno, errno's cell back *)
  envA Σ2 (cl_push c (f, 2%nat)) s' m4 (owned r') (wz (sp1 - 160 - vla_R vS)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m3 m4 (wz (sp1 - 160 - vla_R vS))
    ((sp1 - 128 - vla_R vS, sp1 - 128 - vla_R vS + sz) :: ERRNO_IV) ->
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
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m5 Σ3 r' file (dp + zlen pin) rest.
Proof using AF LAWS CLAWS PUSH LAWK FDROP ZRDK ZRIK L_csub LV24.
  intros until fn. intros HI HS HSZ ZPR HW. pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                          & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  exact (vla_world_postGE i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pin rest vS sz (sp1 - 4192) m3 Σ1
           s' m4 Σ2 r' m5 Σ3 fn HI ltac:(lia) HSZ ltac:(lia) ZPR HW).
Qed.

End VlaW.
